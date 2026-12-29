"""Replay the studies off-tree and check the evidence for each diagnosis."""
import ast
import csv
import itertools
import json
import math
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "experiments"
FIRST = "v01_limit_to_research"
SECOND = "v02_monotonicity"
THIRD = "v03_pattern_stock"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def verify_audit(directory, traces, name):
    rows = [json.loads(line) for line in read_lines(directory / (name + ".jsonl"))]
    keys = {(r["seed"], r["kind"]) for r in rows}
    require(len(rows) == 800 and keys == set(traces), f"{name}: missing or duplicate rows")
    for row in rows:
        seed, kind = key = row["seed"], row["kind"]
        rng = random.Random(seed)
        i, j, k = rng.sample(range(8), 3)
        ids = rng.sample(range(256), 256)
        initial = set(ids[:8 if name == "sparse" else 32])
        prior = set() if name == "sparse" else traces[key]
        pool = set(ids[32:128])
        require(prior <= pool, f"invalid previous question {key}")

        def check(seen, proof):
            # Independent check via set inclusion in place of integer masks.
            bits = {x: {b for b in range(8) if (x >> b) % 2} for x in seen}
            positives = set()
            for x, positions in bits.items():
                a, b, c = i in positions, j in positions, k in positions
                if {"single": a, "pair": a and b, "nested": (a and b) or c,
                    "xor": a != b}[kind]:
                    positives.add(x)
            pairs = {(p, n) for p in positives for n in seen - positives
                     if bits[p].issubset(bits[n])}
            valid = tuple(proof) in pairs if proof is not None else not pairs
            require(valid, f"invalid evidence {key}: {proof}")

        check(initial, row["initial"])
        check(initial | prior, row["before_audit"])
        for mode in ("random", "directed"):
            asked = row[mode]["asked"]
            proof = row[mode]["proof"]
            require(len(set(asked)) == len(asked) <= 6 and set(asked) <= pool - prior,
                    f"question reuse, leak or budget overrun {key}")
            require(proof is not None or len(asked) == 6, f"premature stop {key}")
            seen = initial | prior
            for x in asked:
                check(seen, None)
                seen = seen | {x}
            check(seen, proof)
    print(f"{name}: {len(rows)} paired records and all witnesses verified")


def verify_stock(directory, trace, earlier):
    """Check every question of v0.3 by set inclusion, then recount its tables from scratch."""
    bits = [{b for b in range(8) if (x >> b) % 2} for x in range(256)]
    rising = {(p, n) for p in range(256) for n in range(256) if bits[p].issubset(bits[n])}
    kinds, groups, rules = {}, defaultdict(Counter), defaultdict(Counter)
    drawn, checked, repeated = None, 0, 0
    for line in trace:
        width, seed, table, record = json.loads(line)
        if drawn != (width, seed):
            drawn = width, seed
            rng = random.Random(seed)
            features = rng.sample(range(8), width)
            ids = rng.sample(range(256), 256)
            first, pool = ids[:8], set(ids[32:128])
            cell = [sum(2 ** i for i, f in enumerate(features) if f in bits[x]) for x in range(256)]
        outputs = f"{table:0{2 ** width}b}"[::-1]
        if (width, table) not in kinds:
            falls = any(outputs[p] > outputs[n] for p, n in rising if max(p, n) < 2 ** width)
            kinds[width, table] = ("monotone" if not falls else
                                   "middle" if outputs[0] + outputs[-1] == "01" else "edge")
        group = kinds[width, table]
        if width == 4:
            require(group == "middle" and all(
                any(outputs[x] != outputs[x ^ 2 ** i] for x in range(16)) for i in range(4)),
                f"rule {table} does not need four features")
            group = "four_inputs"

        def clashes(seen):
            return rising.intersection(itertools.product(
                [x for x in seen if outputs[cell[x]] == "1"],
                [x for x in seen if outputs[cell[x]] == "0"]))

        tallies = [groups[group]] + ([rules[outputs, group]] if width == 3 else [])
        for tally in tallies:
            tally["runs"] += 1
            tally["initial"] += bool(clashes(first))
        for name, (asked, proof) in record.items():
            case = (width, seed, table, name)
            seen = first + asked
            require(len(set(asked)) == len(asked) <= 6 and pool.issuperset(asked),
                    f"question reuse, leak or budget overrun {case}")
            if proof:
                require(tuple(proof) in clashes(seen), f"invalid evidence {case}")
                require(not asked or not clashes(seen[:-1]), f"late stop {case}")
            else:
                require(len(asked) == 6 and not clashes(seen), f"missed evidence {case}")
            for tally in tallies:
                tally[name] += bool(proof)
                tally[name + "_questions"] += len(asked)
            checked += 1
            if width == 3 and (seed, table) in earlier and name in earlier[seed, table]:
                require(asked == earlier[seed, table][name]["asked"], f"differs from v0.2 {case}")
                repeated += 1

    require(Counter(k for (width, _), k in kinds.items() if width == 3)
            == {"monotone": 20, "edge": 190, "middle": 46}, "v0.3 rule count changed")
    require(repeated == 2 * len(earlier) == 1600, "v0.2 questions not covered")
    summary = json.loads((directory / "summary.json").read_text(encoding="utf-8"))
    # Distinct rules on at most k of 8 features, by inclusion and exclusion.
    size = {k: sum(math.comb(8, j) * sum((-1) ** i * math.comb(j, i) * 2 ** 2 ** (j - i)
                                         for i in range(j + 1)) for j in range(k + 1))
            for k in (2, 3)}
    require(summary.pop("patterns") == {"stock2": size[2], "stock3": size[3],
                                        "scrambled": size[3]}, "v0.3 stock is incomplete")
    require(summary == groups, "v0.3 summary does not follow from the questions")
    with (directory / "results.csv").open(encoding="utf-8", newline="") as f:
        table = {(r.pop("rule"), r.pop("group")): {k: int(v) for k, v in r.items()}
                 for r in csv.DictReader(f)}
    require(table == rules, "v0.3 table does not follow from the questions")
    print(f"v0.3: {checked} question sequences verified, {repeated} of them identical to v0.2")


def verify_choice():
    """Rebuild the README example of v0.3 from plain tuples: seed 30, (a XOR b) OR c."""
    rng = random.Random(30)
    i, j, k = [2 ** f for f in rng.sample(range(8), 3)]
    ids = rng.sample(range(256), 256)
    seen = {x: int(bool(x & i) != bool(x & j) or bool(x & k)) for x in ids[:8]}
    fits = set()
    for features in itertools.combinations(range(8), 3):
        cell = [sum((x >> f) % 2 * 2 ** n for n, f in enumerate(features)) for x in range(256)]
        for outputs in itertools.product((0, 1), repeat=8):
            if all(outputs[cell[x]] == y for x, y in seen.items()):
                fits.add(tuple(outputs[c] for c in cell))

    def proving(x):
        """Patterns whose expected answer at x would complete a counterexample."""
        above = any(y and z | x == x for z, y in seen.items())
        below = any(not y and z & x == x for z, y in seen.items())
        return sum(above and not p[x] or below and p[x] for p in fits)

    require(len(fits) == 42 and proving(130) == 30 == max(map(proving, ids[32:128])),
            "v0.3 example changed")
    print("v0.3: example rebuilt, 30 of 42 fitting patterns expect the counterexample")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        first, second, third = (Path(tmp) / name for name in (FIRST, SECOND, THIRD))
        for target in (first, second, third):
            target.mkdir()
            shutil.copyfile(ROOT / target.name / "run.py", target / "run.py")
        out = subprocess.check_output([sys.executable, "run.py"], cwd=first)
        require(out.decode("ascii").splitlines() == read_lines(ROOT / FIRST / "summary.txt"),
                "v0.1 summary changed")
        # Original v0.1 uses text mode for CSV. On Windows the writer's
        # CRLF can be translated twice. Normalize only the disposable copy.
        table = first / "results.csv"
        table.write_bytes(table.read_bytes().replace(b"\r\r\n", b"\r\n"))
        require(read_lines(first / "results.csv") == read_lines(ROOT / FIRST / "results.csv"),
                "v0.1 observations changed")
        with (first / "results.csv").open(encoding="utf-8", newline="") as f:
            rows = list(csv.DictReader(f))
        keys = {(r["seed"], r["kind"], r["mode"]) for r in rows}
        require(len(keys) == len(rows) == 3200, "missing or duplicate v0.1 rows")
        traces = {(int(r["seed"]), r["kind"]):
                  {q for step in ast.literal_eval(r["trace"]) for q in step[4]}
                  for r in rows if r["mode"] == "linked"}
        print("v0.1: 3200 rows and summary reproduced")
        subprocess.run([sys.executable, "run.py"], cwd=second, check=True)
        for file in ("replay.jsonl", "sparse.jsonl", "summary.json"):
            require(read_lines(second / file) == read_lines(ROOT / SECOND / file),
                    f"v0.2 output changed: {file}")
        for name in ("replay", "sparse"):
            verify_audit(second, traces, name)
        print("v0.2: all outputs reproduced")

        with (third / "trace.jsonl").open("wb") as f:
            subprocess.run([sys.executable, "run.py", "--trace"], cwd=third, stdout=f, check=True)
        for file in ("results.csv", "summary.json"):
            require(read_lines(third / file) == read_lines(ROOT / THIRD / file),
                    f"v0.3 output changed: {file}")
        # The four rules of v0.1 and v0.2 as truth tables on (a, b, c).
        code = {"single": 0b10101010, "pair": 0b10001000, "nested": 0b11111000, "xor": 0b01100110}
        earlier = {(r["seed"], code[r["kind"]]): r
                   for r in map(json.loads, read_lines(second / "sparse.jsonl"))}
        with (third / "trace.jsonl").open(encoding="utf-8") as f:
            verify_stock(third, f, earlier)
        verify_choice()
        print("v0.3 pattern stock: all outputs reproduced", flush=True)

    subprocess.run([sys.executable, str(ROOT / "v03_operator_synthesis" / "verify.py")],
                   check=True)


if __name__ == "__main__":
    main()
