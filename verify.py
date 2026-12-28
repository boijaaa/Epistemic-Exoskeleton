"""Replay both studies off-tree and check the evidence for each diagnosis."""
import ast
import csv
import json
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "experiments"
FIRST = "v01_limit_to_research"
SECOND = "v02_monotonicity"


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


def main():
    with tempfile.TemporaryDirectory() as tmp:
        first, second = Path(tmp) / FIRST, Path(tmp) / SECOND
        for target in (first, second):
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


if __name__ == "__main__":
    main()
