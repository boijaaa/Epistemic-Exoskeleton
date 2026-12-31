"""Audit files, optionally run all numerical trials in a temporary directory.
Use Lean 4.32.0 with the pinned LANA version for kernel checks."""
from pathlib import Path
import json,os,sys,hashlib,re,subprocess,shutil,tempfile
root=Path(__file__).resolve().parent
def read(path):return (root/path).read_text()
def data(name):return json.loads(read('laboratory/'+name+'.json'))
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def audit():
    for paths,log,N in [('CurveShift.lean','baseline.log',195),('NormGrid.lean','standalone.log',253)]:
        lines=read('logs/'+log).splitlines()
        assert len(lines)==N==read(paths).count('#print axioms ')
        for s in lines:
            if s.endswith('does not depend on any axioms'):continue
            m=re.fullmatch(r"'[^']+' depends on axioms: \[(.*)\]",s)
            assert m and set(m[1].split(', '))<={'Classical.choice','propext','Quot.sound'},s
    assert read('logs/exitcode.txt').strip()=='0'
    neg=read('logs/Trial.log')
    assert read('logs/Trial.exit').strip()=='1'
    assert neg.count('error:')==neg.count('error: unsolved goals')==2 and 'sorryAx' not in neg
    assert '⊢ ∑ i ∈ T, Real.exp (finitePart D i) / divisor T i' in neg
    assert '⊢ halfScore T (finitePos D)' in neg
    n=data('norm_results')
    h=n['hits']
    assert n['n']==80000 and n['feasible']==48448 and n['any_cert']==46918
    assert h['replay_learned']==h['replay_silent']==46827 and h['fixed_0_48_96']==47607
    assert h['no_history_learned']-h['no_history_silent']==1077
    a=data('anonymous')
    assert a['result']['tried']==18888 and not a['rotated']['valid']
    assert a['verified']==a['result']['valid']==[[[1,0,-2,0,0,1],2]]
    assert a['checks']['upper']==a['test']==4096
    assert a['success_masks']==8 and a['same_size']['success_masks']==1
    f=data('curves')
    assert f['curves']==len(f['rows'])==600
    assert f['within_factor_two']['(0, 1, 96) drop']==600
    print("Archived checks passed. Lean was not rerun by this script.")
def replay():
    with tempfile.TemporaryDirectory() as folder:
        t=Path(folder)/'experiment'
        shutil.copytree(root,t,ignore=shutil.ignore_patterns('*.part','__pycache__','Trial.lean'))
        outputs=['NormGrid.lean','laboratory/norm_results.json','laboratory/anonymous.json','laboratory/curves.json']
        for f in outputs:(t/f).unlink()
        env=dict(os.environ,OPENBLAS_NUM_THREADS='1')
        for script in ['norm_probe.py','anonymous.py','curves.py']:
            subprocess.run([sys.executable,'-B',script],cwd=t/'laboratory',check=True,env=env,stdout=subprocess.DEVNULL)
        subprocess.run(['bash','join.sh'],cwd=t,check=True,env=env)
        for f in outputs:
            assert sha(t/f)==sha(root/f),f
            print('Matched',f)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    audit()
    if '--replay' in sys.argv:replay()
