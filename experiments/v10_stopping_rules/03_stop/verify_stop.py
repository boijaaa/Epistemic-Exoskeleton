"""Checks of saved records independent of the learning program."""
from pathlib import Path
from collections import Counter
import csv,json
p=Path(__file__).resolve().parent/'output'
def verify(x):
    if not x:raise RuntimeError('check failed')
def data(name):
    with (p/(name+'.csv')).open() as f:return list(csv.DictReader(f))
def x(q):
    j,i=divmod(q,16)
    return i.bit_count()%2 +2*(j.bit_count()%2)+4*(i%8)+32*(j%8)
cat=data('catalog')
verify(len({r['truth'] for r in cat})==len(cat)==128)
verify(Counter(r['group'] for r in cat)==dict(K=11,A3=18,B2=6,R=93))
preds=[];targets=[]
for i,row in enumerate(cat):
    verify(i==int(row['id']))
    y=int(row['truth'],16)
    t=cat[int(row['matched_known'])]
    verify(t['group']=='K' and t['prefix']==row['prefix'])
    pred=[int(a,16) for a in json.loads(row['prediction'])]
    path=json.loads(row['additional'])
    ns=json.loads(row['n'])
    verify(len(pred)==len(ns)==1+len(path) and ns[-1]==1)
    verify(len(path)+len(json.loads(row['prefix']))<=8)
    verify((pred[0]==y)==(row['group']=='K'))
    verify(pred[0]==int(t['truth'],16))
    if row['group'] in ('A3','B2'): verify(pred[-1]==y)
    for j,(q,z) in enumerate(path):
        verify(ns[j]>ns[j+1] and (y>>x(q))&1==z)
        verify(all((v>>x(q))&1==z for v in pred[j+1:]))
    preds.append(pred)
    targets.append(y)
S={(r['seed'],r['policy'],r['state']):int(r['action']) for r in data('qvalues') if r['phase']=='mixed'}
ds=data('decisions')
for r in ds:
    i=int(r['id']);k=int(r['extra'])
    verify((preds[i][k]==targets[i])==bool(int(r['correct'])))
    steps=json.loads(cat[i]['n'])
    for j,n in enumerate(steps):
        if n==1 or not S.get((r['seed'],r['policy'],str(n)),0):break
    verify(k==j)
for s in range(32):
    for variant in ['none','future8','exact','explore']:
        dd={int(r['id']):int(r['extra']) for r in ds if r['seed']==str(s) and r['policy']==variant}
        verify(len(dd)==128)
        for i,r in enumerate(cat):
            verify(bool(dd[i])==bool(dd[int(r['matched_known'])]))
for r in data('online_sample'):
    i=int(r['id']); k=int(r['extra'])
    verify(cat[i]['group'] in ('R','K'))
    pts=set(map(int,r['future_points'].split()))
    verify(len(pts)==8)
    forbidden={q for q in range(256) if not q%16 or q<16}
    forbidden.update(q for a,q,*_ in json.loads(cat[i]['prefix']) if isinstance(q,int))
    forbidden.update(q for q,z in json.loads(cat[i]['additional']))
    verify(not pts&forbidden)
    verify(any(((targets[i]^preds[i][k])>>x(q))&1 for q in pts)==bool(int(r['failed'])))
scores=data('scores')
def results(name,group,phase='mixed'):
    d=[z for z in scores if z['phase']==phase and z['policy']==name and z['group']==group]
    verify(len(d)==32)
    return [sum(int(r[k]) for r in d) for k in ['correct','reopen','queries']]
verify(results('future8','T')==[654,756,1820])
verify(results('future8','K')==[352,340,677])
verify(results('exact','T')==[768,768,2080])
verify(results('none','T')==results('shift','T')==[0,0,0])
for r in data('random_budget'):
    verify(sum(int(z['extra']) for z in ds if z['policy']=='future8' and z['seed']==r['seed'] and z['group']=='T')==int(r['budget']))
print('Verified 128 rules, 24 prefix twins, 32 seeds, decisions, probe separation on seed 0 and equal budgets.')
