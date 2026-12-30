"""Build v0.14 and the formalized v0.15 theorems from source in an empty directory."""
from pathlib import Path
import argparse
import csv
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parents[1] / "v14_elementary_my_dear" / "any_base.lean"
MODULES = [
    "any_base", "Chains", "Circuit", "Representatives",
    "DigitLift", "Greedy", "Owner", "Quota", "Asymptotic", "Arbitrary",
    "General", "Bounds", "Weight", "Examples", "Eleven",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "General.main", "General.construct", "Arbitrary.arbitrary_bounds",
    "Eleven.all_digits", "Eleven.twelve_times_ten", "Eleven.twice",
    "Representatives.realize", "Weight.produce", "Weight.unique",
    "Examples.upper12_10", "Examples.shortest12_9", "Examples.shortest13_9",
    "Examples.shortest13_10", "DigitLift.two_step",
    *(f"Examples.shortest11_{m}" for m in range(5, 11)),
    *(f"CarryBounds.lower{m}" for m in range(5, 11)),
}


def check_inputs():
    data = {}
    for p in [HERE.parent / "examples.csv", HERE.parent / "times_5_to_8" / "examples.csv"]:
        with p.open(encoding="utf-8", newline="") as f:
            for x in csv.DictReader(f):
                if x.get("route", "series") != "series":
                    continue
                key = (int(x["base"]), int(x.get("m", x.get("multiplier"))))
                data[key] = (x["input"], x["output"])
    source = (HERE / "Examples.lean").read_text(encoding="utf-8")
    entries = re.findall(r"theorem ((?:shortest|upper)(\d+)_(\d+))\b.*?"
                         r"Weight\.produce \(s := \d+\) \(n := (\d+)\).*?"
                         r"\(N := (\d+)\)", source, re.S)
    found = set()
    for label, b, m, n, value in entries:
        b, m, n, value = map(int, (b, m, n, value))
        w, y = data[b, m]
        if len(w) != n or len(y) != n or int(w, b) != value or int(y, b) != m*value % b**n:
            raise RuntimeError(f"CSV disagreement in {label}")
        found.add("Examples." + label)
    if found != {x for x in EXPECTED if x.startswith("Examples.")}:
        raise RuntimeError("Missing or unexpected examples")
    print("Lean input values, lengths and CSV products matched:", len(found), flush=True)


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.13.0 executable")
    args = parser.parse_args()
    exe = shutil.which(args.lean)
    if not exe:
        raise SystemExit("Lean 4.13.0 not found. Set PATH or pass --lean /path/to/lean")
    exe = os.path.abspath(exe)
    check_inputs()
    files = [PRIOR] + [HERE / (m + ".lean") for m in MODULES[1:]]
    if {p.name for p in HERE.glob("*.lean")} != {p.name for p in files[1:]}:
        raise RuntimeError("Unexpected module list")
    with tempfile.TemporaryDirectory(prefix="ee-lean-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        version = subprocess.check_output([exe, "--version"], cwd=tmp, env=env, text=True)
        if not re.search(r"version 4\.13\.0\b", version):
            raise SystemExit(f"Expected Lean 4.13.0, got {version.strip()}")
        print(version.strip(), flush=True)
        reported = set()
        for p in files:
            shutil.copyfile(p, Path(tmp) / p.name)
            print("Checking", p.name, flush=True)
            result = subprocess.run([exe, "-s", "65536", "-o", p.stem + ".olean", p.name],
                                    cwd=tmp, env=env, text=True, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            log = result.stdout
            print(log, end="", flush=True)
            result.check_returncode()
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                raise RuntimeError(f"Unfinished proof in {p.name}")
            for label, names in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
                unexpected = set(x.strip() for x in names.split(",") if x.strip()) - ALLOWED
                if unexpected:
                    raise RuntimeError(f"{label} uses {sorted(unexpected)}")
                reported.add(label)
            reported.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
        if EXPECTED - reported:
            raise RuntimeError(f"Missing checks: {sorted(EXPECTED - reported)}")
        print(f"PASS. {len(files)} modules (including v0.14), {len(reported)} axiom reports.")


if __name__ == "__main__":
    check()
