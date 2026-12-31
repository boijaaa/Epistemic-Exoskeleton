"""Audit the supplied results. --replay runs all numerical tests in a temporary copy."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from collections import Counter
import hashlib, json, shutil, subprocess, sys, re, math
root=Path(__file__).resolve().parent
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for line in (root/'logs/locked').read_text().splitlines():
    h,p=line.split()
    assert digest(root/p)==h,p
def read(name):return json.loads((root/name).read_text())
run=read('logs/pipeline.json')
for name in ('train','test','stress'):
    data=read(('opaque/' if name=='train' else 'data/')+name+'.json')
    truth=read('data/'+name+'_hidden.json')
    for rec,info in zip(data,truth,strict=True):
        keys=[]
        for row,(l,a,r) in zip(rec['x'],info,strict=True):
            m,p,g,j,e=row
            m,p,j,e=map(int,(m,p,j,e)); g=F(g)
            assert 1<=j<=(l-1)//2 and math.gcd(a,l)==1
            assert p-2>=e*r and (r*a)%(2*l)==0
            assert m+g==F(j*j*a,2*l*e)
            assert 0<=g<(7 if name=='stress' else 1)
            q=(2*e*g).denominator
            assert q==l
            keys.append(q)
        assert rec['y']==int(len(set(keys))==1)
    t=run['theta'][name]
    assert t['correct']==len(data) and t['first']=={'2':len(data)//2}
assert run['shanti']['first']==dict(zip("123456",[0,4788,240,1900,184,36]))
for runset in run['runs']:
    for s in ['test','stress']:
        for k,d in runset[s]['policies'].items():
            assert sum(d['picks'])==run['n']
            z=sum(n*m['reward'] for n,m in zip(d['picks'],run['masks'][s],strict=True))
            assert abs(z/run['n']-d['reward'])<1e-12
rigid=read('logs/rigid.json')
assert set().union(*map(set,rigid['blocks']))==set(range(1,17))
assert all(x[i]<min(x[:i]+x[i+1:]) for i,x in enumerate(rigid['cost']))
b=read('logs/budget.json')['summary']
assert b['total']==500 and b['sufficient_counts']==[26,35,42] and b['shifted_sum']==0
print('Input tables, mask counts, 9 selection runs, block certificate, controls OK')
log=root/'logs/standalone.log'
if log.exists() and (root/'logs/exitcode.txt').exists():
    s=log.read_text()
    assert (root/'logs/exitcode.txt').read_text().strip()=='0'
    assert not any(v in s for v in ['warning:', 'error:', 'error(', 'sorryAx'])
    audit=re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)",s,re.M)
    assert len(audit)==(root/'ThetaJoint.lean').read_text().count('#print axioms '),len(audit)
    for ar in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s):
        assert set(ar.replace('\n',' ').replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound'}
    assert 'Iut.Joint.exact312' in audit and 'Iut.Joint.Selected.masked312' in audit
    print('Standalone Lean log OK, axiom reports',len(audit))
else: raise FileNotFoundError('Missing Lean log or exit code')
negative=(root/'logs/Negative.log').read_text()
assert negative.count('error:')==1 and 'error: unsolved goals' in negative and 'residueMean D ≤ excess D' in negative
print('Unconditional trial stopped at the recorded inequality')
order=json.loads(subprocess.check_output([sys.executable,'-B',str(root/'lab/order_control.py')]))
assert order==read('logs/order_control.json')
print('Shuffled order control OK')
if '--replay' in sys.argv:
    with TemporaryDirectory() as tmp:
        base=Path(tmp)/'bundle'
        shutil.copytree(root,base,ignore=shutil.ignore_patterns('*.zip','__pycache__','.git','.lake','lana'))
        for p in ['lab/gen.py','opaque/learn.py','lab/pipeline.py','lab/certify.py','lab/budget.py']:
            subprocess.run([sys.executable,'-B',p],cwd=base,check=True,stdout=subprocess.DEVNULL)
        subprocess.run(['bash','assemble.sh'],cwd=base,check=True)
        targets=['ThetaJoint.lean','Selected.lean','logs/rigid.json','logs/budget.json','logs/pipeline.json','opaque/train.json']
        targets.extend('data/'+f.name for f in (root/'data').glob('*.json'))
        for f in targets:assert digest(root/f)==digest(base/f),f
        print('Byte-identical replay',len(targets),'files')
