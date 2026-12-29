"""Audit the observations from the linked arm, with labels revealed on demand."""
import ast
import csv
import json
import random
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "v01_limit_to_research" / "results.csv"
BUDGET = 6


def scenario(seed, kind):
    # Replay the draw order of v0.1. Only the evaluator knows the rule.
    rng = random.Random(seed)
    a, b, c = rng.sample(range(8), 3)
    ids = rng.sample(range(256), 256)

    def label(x):
        u, v, w = [(x >> j) & 1 for j in (a, b, c)]
        return {"single": u, "pair": u & v, "nested": (u & v) | w, "xor": u ^ v}[kind]

    return ids, label, [f"x{j}" for j in (a, b, c)]


def below(x, y):
    """Componentwise order on the eight input bits."""
    return x & y == x


def witness(seen):
    for low, value in seen.items():
        if value:
            for high, other in seen.items():
                if not other and below(low, high):
                    return [low, high]
    return None


def score(x, seen):
    # Each comparison can refute monotonicity for one of the two labels.
    return sum(below(z, x) if bit else below(x, z) for z, bit in seen.items())


def audit(observed, available, label, strategy):
    seen = dict(observed)
    pool = list(available)
    asked = []
    proof = witness(seen)
    while not proof and len(asked) < BUDGET and pool:
        # pool is in the original random order, shared by both strategies.
        x = pool[0] if strategy == "random" else max(pool, key=lambda q: score(q, seen))
        pool.remove(x)
        seen[x] = label(x)
        asked.append(x)
        proof = witness(seen)
    return asked, proof


def run(sparse=False):
    with SOURCE.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            if row["mode"] != "linked":
                continue
            seed, kind = int(row["seed"]), row["kind"]
            ids, label, features = scenario(seed, kind)
            assert features == [row[k] for k in "abc"]
            train = {x: label(x) for x in ids[:8 if sparse else 32]}
            trace = [] if sparse else ast.literal_eval(row["trace"])
            prior = [q for item in trace for q in item[4]]
            assert len(set(prior)) == len(prior) and set(prior) <= set(ids[32:128])
            seen = {**train, **{x: label(x) for x in prior}}
            available = [x for x in ids[32:128] if x not in seen]
            result = dict(seed=seed, kind=kind, initial=witness(train),
                          before_audit=witness(seen))
            for strategy in ("random", "directed"):
                asked, proof = audit(seen, available, label, strategy)
                result[strategy] = {"asked": asked, "proof": proof}
            yield result


def summarize(records):
    counts = defaultdict(Counter)
    for r in records:
        c = counts[r["kind"]]
        c["n"] += 1
        for key in ("initial", "before_audit"):
            c[key] += int(bool(r[key]))
        for key in ("random", "directed"):
            c[key] += int(bool(r[key]["proof"]))
            c[key + "_queries"] += len(r[key]["asked"])
        if r["directed"]["proof"] and not r["random"]["proof"]:
            c["directed_only"] += 1
        if r["random"]["proof"] and not r["directed"]["proof"]:
            c["random_only"] += 1
    return {k: dict(c) for k, c in counts.items()}


if __name__ == "__main__":
    summaries = {}
    for name in ("replay", "sparse"):
        records = list(run(sparse=name == "sparse"))
        Path(name + ".jsonl").write_text(
            "".join(json.dumps(r) + "\n" for r in records), encoding="utf-8")
        summaries[name] = summarize(records)
    Path("summary.json").write_text(
        json.dumps(summaries, indent=2, sort_keys=True) + "\n", encoding="utf-8")
