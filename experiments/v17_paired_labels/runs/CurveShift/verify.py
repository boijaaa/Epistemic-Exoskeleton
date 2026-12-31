"""Audit recorded checks and optionally replay data, learning and source assembly."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shutil,sys,subprocess
P=Path(__file__).resolve().parent
def read(f):return (P/f).read_text()
def obj(f):return json.loads(read(f))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def audit():
    for row in read("logs/frozen").splitlines():
        h,n=row.split()
        assert sha(P/"panel"/n)==h,n
    r=obj("logs/reserve_eval.json")["summary"]
    assert r["pairs"]==r["restored"]==r["delta_ok"]==440 and r["matched"]==865
    a=obj("logs/comparison.json")
    assert a["counts"]==[37,0,0] and a["held"]=={"00":853,"01":15,"11":12}
    assert a["recovery"]=={"level":880,"orders":6742,"rows":6742}
    assert a["subsets"]=={"old_pass":42,"subsets":7206,"failures":7206}
    assert a["sieve"]["all_original_tables"]==a["sieve"]["all_shifted_tables"]==0
    t=obj("logs/repair.json")["counts"]
    assert t["old_pass"]["even"]["tables"]==t["old_pass"]["full_shift"]["tables"]==0
    assert t["all"]["full_shift"]["tables"]==4
    a=obj("logs/channels.json")
    assert (a["dev_flips"],a["held_flips"])==(30,12)
    full=[r for r in a["runs"] if r["col"]==0]
    assert len(full)==3 and all(len(r["policy"])==5 and all(q[0]=="bit" and q[2]==3
        for q in r["policy"]) for r in full)
    assert obj("logs/control.json")["verified"]==440
    records=read("logs/standalone.log").splitlines()
    assert len(records)==read("CurveShift.lean").count("#print axioms ")==195
    assert read("logs/exitcode.txt").strip()=="0"
    for r in records:
        if r.endswith("does not depend on any axioms"):continue
        m=re.fullmatch(r"'[^']+' depends on axioms: \[(.*)\]",r)
        assert m and set(m[1].split(", "))<={"propext","Classical.choice","Quot.sound"},r
    bad=read("logs/Negative.log")
    assert bad.count("error:")==1 and "unsolved goals" in bad and "⊢ rest D 0 ≤ ceiling312 D" in bad
    print('Stored results and 195 axiom reports verified. Lean was not rerun.')
def replay():
    targets=['panel/input.json','data/reserve.json','data/input_index.json','data/reserve_index.json',
             'panel/dev.json','logs/reserve_eval.json','panel/observations.json','logs/channels.json',
             'logs/control.json','logs/comparison.json','logs/repair.json','CurveShift.lean']
    with TemporaryDirectory() as td:
        T=Path(td)/'experiment'
        shutil.copytree(P,T,ignore=shutil.ignore_patterns('__pycache__','*.npz','*.part'))
        for f in targets:(T/f).unlink()
        env=dict(os.environ,OPENBLAS_NUM_THREADS='1')
        def run(where,*args):
            subprocess.run(args,cwd=T/where,check=True,env=env,stdout=subprocess.DEVNULL)
        def py(where,*args):run(where,sys.executable,'-B',*args)
        py('.','lab/panels.py')
        py('panel','predict.py','input.json','dev.json')
        py('panel','predict.py','../data/reserve.json','../logs/reserve_eval.json')
        for f in ('control.py','channels.py','observe.py'):py('panel',f)
        py('.','lab/compare.py')
        py('.','lab/repair.py')
        run('.','bash','join.sh')
        for f in targets:assert sha(T/f)==sha(P/f),f
        print('Replayed and verified',len(targets),'files.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    audit()
    if '--replay' in sys.argv:replay()
