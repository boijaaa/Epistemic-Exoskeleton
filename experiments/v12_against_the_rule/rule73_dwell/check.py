"""Check seven Rule 73 records in a temporary directory. Python 3.10+."""
import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
STEPS = {
    "Rule73-HM7": ["proof.py", "analyze.py"],
    "HM7-Shanti": ["check.py", "local_check.py"],
    "Rule73-Powers": ["witness.py", "density.py"],
    "Rule73-54": ["check.sh"],
    "Rule73-Inheritance": ["check.sh"],
    "Rule73-Dwell": ["check.sh"],
    "Rule73-Dwell-Relay": ["check.sh"],
}

def records(path):
    with path.open(encoding="utf-8", newline="") as fp:
        return list(csv.DictReader(fp))

def verify(base):
    for name in STEPS:
        with zipfile.ZipFile(ROOT / (name + ".zip")) as z:
            for member in z.namelist():
                p = Path(member)
                assert p.parts[0] == name and ".." not in p.parts and not p.is_absolute()
            z.extractall(base)
        for p in (ROOT / name).rglob("*"):
            if not p.is_file() or "__pycache__" in p.parts:
                continue
            src = base / p.relative_to(ROOT)
            if p.name == "README.md":
                assert src.read_bytes().split(b"\n", 1)[1] in p.read_bytes()
            else:
                assert p.read_bytes() == src.read_bytes(), p
    print("Seven archives and their browsable files agree.")
    for k in (0,1):
        name = f"errors343_{k}.csv"
        assert (base/"Rule73-Powers"/name).read_bytes() == (base/"Rule73-54"/name).read_bytes()
    early, mid, last = (base / x for x in ("Rule73-Inheritance","Rule73-Dwell","Rule73-Dwell-Relay"))
    old = (early/"words.bin").read_bytes()
    w = (last/"words.bin").read_bytes()
    assert len(old) == 5500000 and len(w) == 9200000 and w.startswith(old)
    assert (mid/"words.bin").read_bytes() == old
    assert (mid/"forks.csv").read_bytes() == (last/"forks.csv").read_bytes()
    assert (ROOT/"Rule73-Cycle.py").read_bytes() == (mid/"Rule73-Cycle.py").read_bytes()
    # Independent parsing of 3-bit groups, ending a round at the next 5.
    y = w.translate(bytes(i & 1 for i in range(256)))
    start, rounds = [], []
    a = b = c = 0
    for m in range(0, len(y)-2, 3):
        v = 4*y[m]+2*y[m+1]+y[m+2]
        if v == 5:
            if start:
                assert 1 <= a <= 7 and 2 <= b <= 8 and 1 <= c <= 7
                rounds.append(f"{a}{b}{c}")
            start.append(m)
            a = b = c = 0
        elif v == 1:
            assert not b and not c
            a += 1
        elif v == 2:
            assert a and not c
            b += 1
        else:
            assert v == 4 and b
            c += 1
    assert start[0] == 0 and len(rounds) == 331328 and start[-1] == 9199950
    # Check every ten-round collision, including overlaps and the final window.
    seen, pairs = {}, set()
    for j in range(len(rounds)-9):
        key = "".join(rounds[j:j+10])
        if key in seen:
            for i in seen[key]:
                assert j+10 < len(rounds) and rounds[i+10] != rounds[j+10]
                pairs.add((i,j))
            seen[key].append(j)
        else:
            seen[key] = [j]
    splits = records(last/"splits.csv")
    assert len(pairs) == len(splits) == 7
    assert sum(start[i] >= len(old) for i,j in pairs) == 2
    for row in splits:
        i,j = (int(row["round"+k]) for k in "12")
        pairs.remove((i,j))
        for k,t in zip("12",(i,j)):
            assert start[t] == int(row["start"+k])
            assert rounds[t+10] == row["next"+k]
            point = int(row["read"+k])
            assert ((w[point]>>3)&1) == int(row["cell"+k])
            assert point+5 == int(row["split"+k])
    assert not pairs
    previous,cut = [],0
    chain = records(last/"bridge.csv")
    assert [int(r["depth"]) for r in chain] == [1,2,3,4,5,6,10]
    for row in chain:
        n,i,j = (int(row[k]) for k in ("depth","a","b"))
        common = row["common"].split()
        assert cut == int(row["cut"]) <= i and i+n < j
        assert rounds[i:i+n] == rounds[j:j+n] == common
        assert not previous or common[-len(previous):] == previous
        assert {rounds[i+n],rounds[j+n]} == {"124","151"}
        previous,cut = common,j+n+1
    print("331328 complete rounds, seven splits after ten, no repeated eleven.")
    print("Verified disjoint 124/151 chain of lengths 1, 2, 3, 4, 5, 6, 10.")

def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",action="store_true",help="Run each archive's standard checks")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        verify(base)
        if args.replay:
            for name, scripts in STEPS.items():
                for script in scripts:
                    print("Checking",name,script,flush=True)
                    command = ["bash"] if script.endswith(".sh") else [sys.executable,"-B"]
                    subprocess.run(command+[script],cwd=base/name,check=True)
    print("All requested checks passed.")

if __name__=="__main__":
    main()
