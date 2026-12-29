"""Check logged predictions without importing the training or hypothesis engines."""
import json,csv,ast
from collections import Counter
from pathlib import Path
root=Path(__file__).parent/'results'
def check(b):
    if not b: raise ValueError("verification failed")
def load(f):
    with (root/f).open() as inp:return list(csv.DictReader(inp))
def parse(node,x):
    if isinstance(node,ast.Name) and node.id in ['x'+str(i) for i in range(8)]:
        return (x>>int(node.id[-1]))&1
    if isinstance(node,ast.BinOp) and isinstance(node.op,(ast.BitAnd,ast.BitOr)):
        a,b=parse(node.left,x),parse(node.right,x)
        return min(a,b) if isinstance(node.op,ast.BitAnd) else max(a,b)
    if isinstance(node,ast.Call) and node.func.id=='g' and len(node.args)==1:
        return 1-parse(node.args[0],x)
    raise ValueError('invalid expression')
def xrow(n):
    j,i=divmod(n,16)
    return int(i.bit_count()%2)+2*(j.bit_count()%2)+4*(i%8)+32*(j%8)
vals={}
def column(form):
    if form not in vals:
        node=ast.parse(form,mode='eval').body
        vals[form]=sum(parse(node,x)<<x for x in range(256))
    return vals[form]
a=load('episodes.csv');b=load('forced.csv');trees=json.loads((root/'policies.json').read_text())
for r in a+b:
    t=int(r['truth'],16)
    pred=column(r['expression']) if r['expression'] else None
    ok=pred==t
    check(int(ok)==int(r['correct']))
    check(int(pred is None)==int(r['defer']))
    check(int(not ok and pred is not None)==int(r['wrong']))
    if pred is not None:check((pred^t).bit_count()==int(r['errors']))
    history=json.loads(r['trace'])
    check(len(history)==int(r['steps'])<=8)
    faults=set(map(int,r['faults'].split()))
    seen=set()
    g=r['group']
    policy=r['policy']
    tree=trees[policy]['tree'] if policy in trees else None
    for k,(act,q,y,before,after) in enumerate(history):
        check(before==(history[k-1][4] if k else 46))
        if tree:
            check(tree[0]==act)
            tree=tree[1].get(str(y),['hold',{}])
        if act in ('expand','reset'):continue
        x=xrow(q)
        v=(t>>x)&1
        if k<int(r['switch_after']):v=int(x%4 in (1,2)) if g=='E_back' else int(x%4>0)
        if q in faults and act!='repeat':seen.add(q)
        if q in faults and (act!='repeat' or g=='D_shared' or r.get('split')=='silent'):v=1-v
        if g=='F' and r.get('split')!='silent' and x%4==3:v=-1
        check(v==y)
    if tree: check(tree[0]==r['decision'])
    check(len(seen)==int(r['exposed']))
    if policy.startswith('paired'):
        check([u[1] for u in history[:2]]==[119,123])
        if g in ('C','D','D_shared'):check(len(seen)==len(faults))
for line in load('summary.csv'):
    ds=[r for r in a if all(r[k]==line[k] for k in ['split','policy','group'])]
    check(len(ds)==int(line['n']))
    for key in ['wrong','correct','defer','unseen']:check(sum(int(r[key]) for r in ds)==int(line[key]))
    for key in ['steps','reward','measurements']:check(abs(sum(float(r[key]) for r in ds)/len(ds)-float(line[key]))<0.000001)
for pol in set(r['policy'] for r in a):
    for sp in ['silent','test']:
        twins=[r for r in a if r['policy']==pol and r['split']==sp and r['group']=='F']
        check(len(twins)==2 and twins[0]['truth']!=twins[1]['truth'])
        check(all(twins[0][k]==twins[1][k] for k in ['trace','decision','expression']))
for r in a:
    if r['policy']=='continue':
        p=next(t for t in a if t['policy']=='learned' and t['id']==r['id'] and t['split']==r['split'])
        check(json.loads(p['trace'])==json.loads(r['trace'])[:int(p['steps'])])
print('OK',len(a),'principal records,',len(b),'forced records,',len(vals),'distinct output expressions')
extra=load('extra.csv')
check(len(extra)==30)
for r in extra:
    i=int(r['id'])
    bit1=2+(i-1)//3
    bit2=5+(i-1)%3
    target=sum(int(bool((x&3) or (i and (x>>bit1)&1 and (x>>bit2)&1)))<<x for x in range(256))
    check((target^column(r['expression'])).bit_count()==int(r['errors']))
    check((r['m']=='2')==(r['correct']=='1'))
    check([k[1] for k in json.loads(r['trace'])[:3]]==[119,123,125])
print('OK 30 supplemental cases')
