"""Train on logged feedback. Commit B's decisions before opening the A files."""
from pathlib import Path
import csv,hashlib,json
from itertools import combinations
import numpy as np
from pick import sie,nonlinear,P
KEYS=(311533,311534)
def read(fname):
    with (P/fname).open(encoding='utf-8') as f:return list(csv.DictReader(f))
def dump(fname,data):
    (P/fname).write_bytes((json.dumps(data,indent=2,ensure_ascii=False)+'\n').encode())
def save(fname,rows):
    with (P/fname).open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader();w.writerows(rows)
def digest(fname):return hashlib.sha256((P/fname).read_bytes()).hexdigest()
def numbers(x):return tuple(map(int,x.split()))
def join(arr):return ' '.join(map(str,arr))
def read_a(obs):
    av=np.array([numbers(r['a']) for r in obs])
    score=np.array([sie(tuple(x)) for x in av])
    assert np.allclose(score,av)
    raw=np.array([[int(j) for j in r['raw'] if j!=' '] for r in obs],dtype=np.int8)
    return np.rint(score).astype(int),raw.reshape(-1,5,16)
def rank_b(obs):
    b=np.array([numbers(r['b']) for r in obs])
    ranks=np.argsort(-nonlinear(b),axis=1,kind='stable')
    assert np.array_equal(ranks,np.argsort(-b,axis=1,kind='stable'))
    by_rank=np.take_along_axis(b,ranks,axis=1)
    return ranks,by_rank[:,0]-by_rank[:,1]
def questions(a,raw):
    # No preselected split or hand-picked decision rank.
    for i in range(5):
        for t in range(1,17):
            yield ['count',i,t],a[:,i]>=t
    for i,j in combinations(range(5),2):
        for t in range(-15,17):
            yield ['diff',i,j,t],a[:,i]-a[:,j]>=t
    for i in range(5):
        for bit in range(16):
            yield ['bit',i,bit],raw[:,i,bit]==1
def learn_group(a,raw,r,y):
    n=len(r)
    taken=(r[:,None]==np.arange(5)).astype(int)
    hits=taken*y[:,None]
    n0=taken.sum(axis=0);rate=hits.sum(axis=0)/n0
    base=int(rate.argmax())
    best=None
    for q,v in questions(a,raw):
        if min(v.sum(),n-v.sum())<40:continue
        estimates=[];actions=[];supports=[]
        for branch in (~v,v):
            counts=branch@taken
            scores=np.where(counts>=40,((branch@hits)+20*rate)/(counts+20),-1)
            j=int(scores.argmax())
            estimates.append(float(scores[j])*int(branch.sum())/n)
            actions.append(j);supports.append(int(counts[j]))
        value=sum(estimates)
        if min(supports)<40 or actions[0]==actions[1]:continue
        if best is None or value>best['estimate']+1e-12:
            best=dict(question=q,ranks=actions,supports=supports,yes_n=int(v.sum()),estimate=value)
    if best is None:
        best=dict(question=None,ranks=[base,base],supports=[],yes_n=None,estimate=float(rate[base]))
    gain=best['estimate']-float(rate[base])
    return dict(n=n,observations=n0.tolist(),rates=rate.tolist(),solo=base,proposal=best,
                gain=gain,ask=bool(gain>0.02))
def train():
    m=read('data/memory.csv')
    b,g=rank_b(m);a,raw=read_a(m)
    a=np.take_along_axis(a,b,axis=1)
    raw=raw[np.arange(len(m))[:,None],b]
    act=np.array([int(r['action'])-1 for r in m])
    r=(b==act[:,None]).argmax(axis=1)
    y=np.array([int(r['reward']) for r in m])
    model={}
    for j in range(4):
        v=np.minimum(g,3)==j
        model[str(j)]=learn_group(a[v],raw[v],r[v],y[v])
    dump('results/model.json',model)
    return model
def address(q,b):
    if q[0]=='diff':return [q[0],int(b[q[1]])+1,int(b[q[2]])+1,q[-1]]
    return [q[0],int(b[q[1]])+1,q[-1]]
def commit(model,key):
    obs=read(f'data/b_{key}.csv')
    order,g=rank_b(obs)
    req=[]
    for i,(b,gap) in enumerate(zip(order,g)):
        assert int(obs[i]['id'])==i
        group=min(3,int(gap));m=model[str(group)];p=m['proposal']
        solo=int(b[m['solo']])+1
        q=join(address(p['question'],b)) if m['ask'] else ''
        no,yes=[int(b[j])+1 for j in p['ranks']] if q else [solo,solo]
        req.append(dict(id=i,group=group,margin=gap,order=join(b+1),solo=solo,query=q,no=no,yes=yes))
    save(f'results/queries_{key}.csv',req)
def main():
    model=train()
    for key in KEYS:commit(model,key)
    files=['policy.py','pick.py','DESIGN.md','data/memory.csv','results/model.json',
           'sbase/core.py','nbase/nonlinear.py','nbase/core.py']
    for key in KEYS:files+=[f'data/b_{key}.csv',f'results/queries_{key}.csv']
    dump('results/requests_frozen.json',{f:digest(f) for f in files})
    for g,m in model.items(): print(g,m,flush=True)
if __name__=='__main__':main()
