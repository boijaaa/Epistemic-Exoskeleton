"""Build v0.14 and the formalized v0.15 theorems from source in an empty directory."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import csv
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parents[1] / "v14_elementary_my_dear" / "any_base.lean"

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Parity.lower_bound", "Parity.optimal", "Parity.index_spec", "Parity.best",
    "FlowSearch.agrees_with_bfs", "FlowSearch.exact_correct", "FlowSearch.test_iff",
    "Rigid.OddStrip.family_valid", "Rigid.OddStrip.group_count", "Rigid.count_valid",
    "Wide.safe", "Wide.valid_ev", "Wide.valid_even_all", "Wide.all_group_counts",
    "Strip.growsAt", "Strip.partsAt", "Strip.seriesAt", "Strip.odd_growth",
    "Wide.evGrow", "Wide.valid", "Wide.stretch", "Wide.step", "Wide.all_bases",
    "Wide.difference", "Wide.within", "Wide.range_of_table",
    "Coverage.maximum_formula", "Coverage.exact_of_maximum", "Coverage.Partition.assign",
    "Coverage.Partition.balanced", "Coverage.tail", "Coverage.few", "Coverage.simultaneous",
    "Coverage.marriage", "Coverage.growth", "Coverage.digit_cut",
    "ShortestBFS.exact_correct", "ShortestBFS.graph_size", "ShortestBFS.binary_twice",
    "ProductGraph.equivalent_iff", "ShortestBFS.accepted_iff",
    "AllBases.times01", "AllBases.times2",
    "Length.correct", "Length.through_ten", "Length.flow", "Length.groups",
    "Flow.minimum", "Flow.length_iff", "Flow.minimum_circulation", "Flow.max_exact",
    "Flow.bipartite", "Flow.circulation_iff", "Flow.Network.trail_of_flow",
    "Rigid.valid_even", "Rigid.valid_odd", "Rigid.valid_five", "Rigid.dual", "Rigid.submatrix",
    "Strip.insert", "Strip.series", "Strip.build", "Strip.parts",
    "AllBases.times10_odd", "AllBases.times10_even",
    *(f"AllBases.times{m}" for m in range(5, 10)),
    *(f"Seed.upper{m}" for m in range(5, 11)),
    *(f"Seed.case{m}_{b}" for m in range(5, 11) for b in range(m+1, 16)),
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

    with (HERE.parent / "gaps.csv").open(encoding="utf-8", newline="") as f:
        table = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    source = (HERE / "WideGaps.lean").read_text(encoding="utf-8")
    rows = re.findall(r"^  \| (\d+) => \((\d+),(\d+)\)$", source, re.M)
    if (table != [tuple(map(int, row)) for row in rows]
            or [t[0] for t in table] != list(range(9, 41))):
        raise RuntimeError("Gap table disagrees with WideGaps.lean")
    print("Gap rows matched:", len(rows), flush=True)


def audit_all(tmp, env, exe, files):
    """Inspect all theorem declarations in the v0.15 core, including private ones."""
    modules = sorted(set(files) - {PRIOR.stem})
    imports = "".join(f"import {name}\n" for name in modules)
    names = ",".join("`" + name for name in modules)
    source = "import Lean\n" + imports + '''
open Lean Elab Command
set_option maxHeartbeats 30000000
run_cmd do
  let env ← getEnv
  let mods : List Name := [''' + names + ''']
  let mut count := 0
  let mut state : CollectAxioms.State := {}
  for (decl,v) in env.constants.toList do
    if let .thmInfo _ := v then
      if let some idx := env.getModuleIdxFor? decl then
        if mods.contains (env.header.moduleNames[idx.toNat]!) then
          state := (((CollectAxioms.collect decl).run env).run state).2
          count := count+1
  if count == 0 then throwError "No theorems found"
  for ax in state.axioms do
    unless [`propext,`Classical.choice,`Quot.sound].contains ax do
      throwError m!"Unexpected dependency {ax}"
  logInfo m!"v0.15 core theorem declarations {count}, axiom dependencies {state.axioms}"
'''
    (Path(tmp) / "Audit.lean").write_text(source, encoding="utf-8")
    subprocess.run([exe, "-s", "65536", "Audit.lean"], cwd=tmp, env=env, check=True)


def check_table(tmp, env, exe):
    """Only these two theorems may use the additional native evaluation axiom."""
    records = Path(tmp) / "all.txt"
    with records.open("wb") as out:
        subprocess.run([sys.executable, "-B", str(HERE / "cases.py")],
                       env=env, stdout=out, check=True)
    rows = records.read_text(encoding="ascii").splitlines()
    classes = 0
    if len(rows) != 2192:
        raise RuntimeError("Expected 2192 certificates")
    for line in rows:
        m, b = map(int, line.split()[:2])
        classes += int(b >= 2 * max(8, 2 * ((m - 1) // 2)) - 1)
    if classes != 1568:
        raise RuntimeError("Expected 1568 residue classes")
    print("Checking 2192 seeds and 1568 residue classes with native_decide", flush=True)
    p = HERE / "native" / "CheckedTable.lean"
    shutil.copyfile(p, Path(tmp) / p.name)
    result = subprocess.run([exe, "-s", "65536", "./" + p.name], cwd=tmp, env=env,
                            text=True, encoding="utf-8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    if {label for label, _ in reports} != {"Wide.through_forty", "Wide.interval"}:
        raise RuntimeError("Missing or unexpected native theorem")
    for label, names in reports:
        if set(x.strip() for x in names.split(",")) - ALLOWED - {"Lean.ofReduceBool"}:
            raise RuntimeError(f"Unexpected axiom in {label}")
    if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
        raise RuntimeError("Unfinished native proof")
    print("PASS. Two additional theorems using Lean.ofReduceBool for the finite table.")


def check():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.13.0 executable")
    parser.add_argument("-j", "--jobs", type=int, default=2, help="Parallel jobs (use -j 1 to limit memory)")
    parser.add_argument("--with-table", action="store_true",
                        help="Also verify the 2192 cases via Lean.ofReduceBool")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Need at least one job")
    exe = shutil.which(args.lean)
    if not exe:
        raise SystemExit("Lean 4.13.0 not found. Set PATH or pass --lean /path/to/lean")
    exe = os.path.abspath(exe)
    check_inputs()
    files = {p.stem: p for p in [PRIOR] + sorted(HERE.glob("*.lean"))}
    order = TopologicalSorter()
    for name, p in files.items():
        source = p.read_text(encoding="utf-8")
        order.add(name, *re.findall(r"^import +(\w+)", source, re.M))
    order.prepare()
    with tempfile.TemporaryDirectory(prefix="ee-lean-") as tmp:
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_NUM_THREADS="1")
        version = subprocess.check_output([exe, "--version"], cwd=tmp, env=env, text=True)
        if not re.search(r"version 4\.13\.0\b", version):
            raise SystemExit(f"Expected Lean 4.13.0, got {version.strip()}")
        print(version.strip(), flush=True)
        reported = set()

        def build(p):
            shutil.copyfile(p, Path(tmp) / p.name)
            print("Checking", p.name, flush=True)
            result = subprocess.run([exe, "-s", "65536", "-o", p.stem + ".olean", p.name],
                                    cwd=tmp, env=env, text=True, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                print(result.stdout, flush=True)
                result.check_returncode()
            return result.stdout

        pending = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while order.is_active():
                for name in order.get_ready():
                    pending[pool.submit(build, files[name])] = name
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for job in done:
                    name = pending.pop(job)
                    p = files[name]
                    log = job.result()
                    print(log, end="", flush=True)
                    if "sorryAx" in log or "declaration uses 'sorry'" in log:
                        raise RuntimeError(f"Unfinished proof in {p.name}")
                    for label, names in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
                        unexpected = set(x.strip() for x in names.split(",") if x.strip()) - ALLOWED
                        if unexpected:
                            raise RuntimeError(f"{label} uses {sorted(unexpected)}")
                        reported.add(label)
                    reported.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
                    order.done(name)
        if EXPECTED - reported:
            raise RuntimeError(f"Missing checks: {sorted(EXPECTED - reported)}")
        audit_all(tmp, env, exe, files)
        print(f"PASS. {len(files)} modules (including v0.14), {len(reported)} axiom reports.", flush=True)
        if args.with_table:
            check_table(tmp, env, exe)


if __name__ == "__main__":
    check()
