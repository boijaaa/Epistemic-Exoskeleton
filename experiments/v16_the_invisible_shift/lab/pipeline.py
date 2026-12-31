"""Joint selection on two finite tasks. Run with Python -B, NumPy and g++."""
from collections import Counter
import csv
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import numpy as np
import ShantiJoint as sj
import search

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "opaque"))
from learn import fit

BASES = {"train": 1065, "test": 64, "stress": 2064}
SEEDS = (91301, 91302, 91303)
COLS = {"replay": 0, "matches_only": 1, "no_history": 2}
N = 50000


def windows():
    with tempfile.TemporaryDirectory() as d:
        exe = Path(d) / "joint"
        subprocess.run(["g++", "-std=c++17", "-O3", HERE / "joint.cpp", "-o", exe],
                       cwd=d, check=True)
        subprocess.run([exe, "3000"], cwd=d, check=True)
        a = list(struct.iter_unpack("=QQ", (Path(d) / "bits.bin").read_bytes()))
    assert len(a) == 3000 - 32 + 1
    out = {}
    for name, base in BASES.items():
        pool = []
        for i in range(84):
            m, g = base + 10*i, 1 << (i % 6)
            c0, w0 = a[m-32]
            c1, w1 = a[m-32+2*g]
            _, wm = a[m-32+g]
            mask = ((c0 ^ c1) & 65535) ^ ((w0 ^ w1 ^ wm) >> 48)
            pool.append(dict(m=m, gap=g, mask=mask, sites=sj.sites(mask),
                             center=[c0 & 65535, c1 & 65535],
                             wall=[w0 >> 48, wm >> 48, w1 >> 48]))
        out[name] = pool
    assert len({r["mask"] for p in out.values() for r in p}) == sum(map(len, out.values()))
    return out


def histories(pools):
    result = {}
    for i, (name, pool) in enumerate(pools.items()):
        bits = np.array([[m["mask"] >> k & 1 for k in range(16)] for m in pool])
        table, raw, counts, active = search.history(bits, 12780+i, n=20)
        assert active == list(range(16)) and np.array_equal(raw, bits)
        result[name] = (table, raw, counts)
    return result


def circuit_cases():
    rows = list(sj.circuits())
    with (HERE / "circuits.csv").open(newline="") as f:
        assert [(int(r["circuit_id"]), r["output_lsb0"], r["intervention_lsb0"])
                for r in csv.DictReader(f)] == [
            (i, sj.display(a), sj.display(b)) for i, (a,b) in enumerate(rows)]
    a,b = map(set, zip(*rows))
    good = set(map(sj.encode, rows))
    bad = sorted(set(map(sj.encode, product(a, b))) - good)
    np.random.default_rng(42137).shuffle(bad)
    splits = dict(zip(BASES, np.array_split(np.array(bad, dtype=np.int64), len(BASES))))
    return sorted(good), {s: v.tolist() for s,v in splits.items()}


def missed(good, bad, mask):
    # Both channels must come from the same witness.
    q = mask * 65537
    signatures = {t & q for t in good}
    return [t for t in bad if t & q in signatures]


def circuit_minima(good, splits):
    survivors = sum(splits.values(), [])
    first = {}
    for size in range(1, 17):
        if not survivors:
            break
        before = len(survivors)
        for pos in combinations(range(16), size):
            survivors = missed(good, survivors, sum(1 << j for j in pos))
        first[size] = before - len(survivors)
    assert not survivors
    return dict(first=first, compatible=len(good), split_negatives={s:len(v) for s,v in splits.items()})


def numeric_cases(records, rule):
    columns, scale = rule
    first = Counter()
    correct = 0
    negatives = []
    for record in records:
        rows = record["x"]
        keys = [(scale * prod(Fraction(r[j]) for j in columns)).denominator for r in rows]
        n = len(rows)
        # For each possible witness, positions where it does NOT match.
        disagree = [sum(1 << i for i,v in enumerate(keys) if v != key) for key in set(keys)]
        # Exhaust all masks, including compatible records. Empty restrictions pass.
        masks = np.arange(1 << n)
        fail = np.ones_like(masks, dtype=bool)
        for d in disagree:
            fail &= (masks & d) != 0
        failure = bool(fail[-1])
        assert failure == bool(np.any(fail))
        correct += (not failure) == record["y"]
        if failure:
            first[min(int(j).bit_count() for j in np.flatnonzero(fail))] += 1
        if not record["y"]:
            negatives.append((n, fail))
    assert correct == len(records)
    return negatives, dict(first=dict(first), compatible=len(records)-sum(first.values()),
                           correct=correct, records=len(records))


def measure(pool, good, bad, negatives):
    metrics = []
    for item in pool:
        mask = item["mask"]
        sh_hits = len(bad) - len(missed(good, bad, mask))
        sh_cost = mask.bit_count()
        restricted = [(mask & ((1 << n)-1), fail) for n,fail in negatives]
        num_hits = sum(int(fail[j]) for j,fail in restricted)
        num_cost = sum(j.bit_count() for j,_ in restricted)
        # Equal task weight, benefit only for actual detections, decreasing in cost.
        sh_score = (sh_hits / len(bad)) * (1 - sh_cost/16)
        num_score = sum((1-j.bit_count()/16) for j,f in restricted if f[j]) / len(restricted)
        score = (sh_score + num_score) / 2
        item.update(shanti_hits=sh_hits, theta_hits=num_hits, theta_rows=num_cost, reward=score)
        metrics.append([score, sh_hits/len(bad), sh_cost,
                        num_hits/len(negatives), num_cost/len(negatives)])
    return np.array(metrics)


FIELDS = ["reward", "shanti_detection", "shanti_rows", "theta_detection", "theta_rows"]


def evaluate(model, hist, metrics, seed, col):
    picks = []
    def capture(ids, u):
        picks.append(ids.copy())
        return u < metrics[ids, 0]
    ans, seen, preview = search.evaluate(model, *hist[:2], capture, seed, col, n=N)
    policy = {}
    names = [name for name in ans if name + "_seen" in ans]
    assert len(names) == len(picks)
    for name, ids in zip(names, picks):
        freq = np.bincount(ids, minlength=len(metrics))
        policy[name] = dict(zip(FIELDS, (freq @ metrics / N).tolist()),
                            binary_hits=ans[name], picks=freq.tolist())
    chosen = dict(zip(names, picks))
    changed = {k:int(np.count_nonzero(chosen["learned"] != chosen[k]))
               for k in ("silent", "shuffle")}
    assert max(changed.values()) <= ans["asked"]
    return dict(policies=policy, changed_selection_vs=changed,
                questions=ans["policy"], anonymous=ans["anonymous"],
                asked=ans["asked"], seen=seen, preview=preview[:3])


def run():
    pools = windows()
    hist = histories(pools)
    records = json.loads((ROOT / "opaque" / "train.json").read_text())
    scores = fit(records)
    winners = [r for r, score in scores.items() if score == max(scores.values())]
    rule, = winners
    good, splits = circuit_cases()
    out = dict(questions=search.Q, seeds=SEEDS, n=N, masks=pools,
               rule=dict(columns_1based=[i+1 for i in rule[0]], scale=rule[1],
                         tried=len(scores), hits=scores[rule], train=len(records)),
               shanti=circuit_minima(good, splits), theta={}, runs=[],
               history={s:t[2] for s,t in hist.items()})
    metrics = {}
    for s in BASES:
        data = records if s == "train" else json.loads((ROOT / "data" / (s+".json")).read_text())
        neg, out["theta"][s] = numeric_cases(data, rule)
        metrics[s] = measure(pools[s], good, splits[s], neg)
    def feedback(ids, u):
        return u < metrics["train"][ids, 0]
    print(out["rule"], out["shanti"], out["theta"], flush=True)
    for seed in SEEDS:
        for label, col in COLS.items():
            model = search.stages(*hist["train"][:2], feedback, seed, col)
            run = dict(seed=seed, mode=label, stages=model[-1])
            for i, s in enumerate(("test", "stress")):
                run[s] = evaluate(model, hist[s], metrics[s], seed+100*i, col)
            out["runs"].append(run)
            print(seed, label, run["test"]["policies"]["learned"]["reward"], flush=True)
    summary = {}
    for s in ("test", "stress"):
        summary[s] = {}
        for label in COLS:
            group = [r[s]["policies"] for r in out["runs"] if r["mode"] == label]
            summary[s][label] = {}
            for name in group[0]:
                vals = np.array([[v[name][f] for f in FIELDS] for v in group])
                summary[s][label][name] = dict(mean=dict(zip(FIELDS, vals.mean(0).tolist())),
                       seed_sd=dict(zip(FIELDS, vals.std(0, ddof=1).tolist())))
    out["summary"] = summary
    (ROOT/"logs"/"pipeline.json").write_text(json.dumps(out, indent=2)+"\n")


if __name__ == "__main__":
    run()
