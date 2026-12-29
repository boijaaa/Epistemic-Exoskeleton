"""Check v0.7 using the standard library, or replay all three studies in a copy."""
import argparse
import csv
import gzip
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
STEPS = {
    "01_rule_acquisition": "run followup foresight analyze check verify_extra report",
    "02_rule_ablation": "experiment supplement check report",
    "03_rule_evolution": "run extras verify export report",
}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def verify_files(folder):
    for manifest in sorted(folder.glob("*.sha256")):
        for line in manifest.read_text(encoding="utf-8").splitlines():
            digest, name = line.split("  ", 1)
            path = folder / name
            require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, path)


def read(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def check(root):
    a, b, c = [root / name for name in STEPS]
    for folder in (a, b, c):
        verify_files(folder)
    source = a / "results/foresight.csv.gz"
    for folder in (b, c):
        require(source.read_bytes() == (folder / "data/observations.csv.gz").read_bytes(),
                "Observation handoff")
    with gzip.open(source, "rt", encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 20603, "Observation count")
    test = [r for r in rows if r["split"] == "test"]
    hits = [sum(int(r[key]) <= 6 for r in test)
            for key in ("free", "cap3", "plan", "plan_cap3")]
    require(len(test) == 15402 and hits == [14634, 14736, 14856, 14835], "Lookahead")
    configs = read(b / "results/configurations.csv")
    clean = [r for r in configs if int(r["numerical_error"]) == 0]
    require(len(configs) == 1024 and min(int(r["count"]) for r in clean) == 4,
            "Minimum number of checks")
    require(any(r["active"] == "610" and r["defective"] == "1984" for r in clean),
            "Four-check configuration")
    shared = read(b / "results/shared_source.csv")
    bad = [r for r in shared if r["wrong"] == "1"]
    require(len(shared) == 64 and len(bad) == 54 and
            all(r["same_source"] == "0" and r["locked_source"] == "512" for r in bad),
            "Shared error")
    for method, counts in (("append", [36864, 1174, 7281, 8455]),
                           ("segment", [36864, 2044, 3544, 5588])):
        series = [r for r in read(c / "results/online.csv")
                  if r["env"] == "ABA" and r["method"] == method]
        require([sum(int(r[k]) for r in series)
                 for k in ("n", "miss", "false_alarm", "err")] == counts, method)
    trials = read(c / "results/identical.csv")
    for rep in range(24):
        rounds = {int(r["round"]): r for r in trials
                  if int(r["rep"]) == rep and r["repair"] == "1"}
        require(len(rounds) == 24 and rounds[8]["active"] == "2" and
                all(rounds[t]["active"] == "0" for t in range(9, 17)) and
                rounds[24]["clauses"] == rounds[8]["clauses"], f"Reactivation {rep}")
    print("OK: manifests, 20,603 observations, 1,024 configurations, "
          "36,864 reports, 24/24 reactivations", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="recompute in a temporary copy")
    args = parser.parse_args()
    check(ROOT)
    if not args.full:
        return
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONOPTIMIZE", None)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name, steps in STEPS.items():
            folder = work / name
            shutil.copytree(ROOT / name, folder, ignore=shutil.ignore_patterns("__pycache__"))
            for step in steps.split():
                print(f"Replaying {name}/{step}.py", flush=True)
                subprocess.run([sys.executable, "-B", step + ".py"], check=True,
                               cwd=folder, env=env)
            verify_files(folder)
        check(work)


if __name__ == "__main__":
    main()
