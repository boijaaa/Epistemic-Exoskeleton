"""Verify all nine 'slow' classes against the published table and graph certificate."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import csv
import sys

here = Path(__file__).resolve().parent
table = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent / "cases.csv"
assert __debug__
with table.open(encoding="utf-8") as f:
    rows = list(csv.DictReader(f))
slow = [r for r in rows if r["status"] == "slow"]
assert len(slow)==9
targets = (here / "targets.txt").read_text().splitlines()
assert len(targets)==len(slow)
for line,r in zip(targets,slow):
    w,lead,*cols = line.split()
    assert len(cols)==int(w)==int(r["pairs"])
    assert 0<=int(lead)<int(w)
    x = cols[1]
    assert x==r["first_clock"]
    assert len(x)==int(r["least_period"])
    assert all(x[n:]+x[:n]!=x for n in range(1,len(x)))
with TemporaryDirectory() as d:
    exe = Path(d) / "verify"
    run(["g++","-std=c++17","-O3",str(here / "verify.cpp"),"-o",str(exe)],check=True)
    out=run([str(exe),str(here / "targets.txt"),str(here / "cert.txt")],
            check=True,text=True,stdout=-1).stdout
    assert out==(here / "results.csv").read_text()
    print(out,end="")
