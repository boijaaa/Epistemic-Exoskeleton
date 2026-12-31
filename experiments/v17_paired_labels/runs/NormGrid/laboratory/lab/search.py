"""Blind side. Anonymous replacement masks, A1 observations per offer, bandit feedback."""
import sys,random
from collections import Counter
from pathlib import Path
import numpy as np
P=Path(__file__).resolve().parents[1]
a1=P/'engine'/'A1-3115'
fb=P/'engine'/'Arise-Feedback'
sys.path[:0]=[str(fb),str(fb/'arise'),str(a1)]
import methods as learner
from policy import questions
import history_check as h
import run as a
S=5
Q=480
NONE=480
QUEST=[t for t,_ in questions(np.zeros((1,5)),np.zeros((1,5,16)))]
assert len(QUEST)==480
CODE=np.array([([0,t[1],0,t[2]] if t[0]=='count' else [1,*t[1:]] if t[0]=='diff' else [2,t[1],0,t[2]]) for t in QUEST]+[[3,0,0,0]])
def history(m,seed,n=80):
    rng=random.Random(seed)
    h.ANS=[tuple(map(int,row))+tuple([0]*(32-len(row))) for row in m]
    h.COMMON=list(map(Counter,zip(*h.ANS)))
    h.INFORMATIVE=[j for j,v in enumerate(h.COMMON) if len(v)>1]
    assert len(h.INFORMATIVE)<=16
    out=np.empty((len(m),n,3),float)
    counts=m.sum(1)
    info=Counter()
    for t in range(len(m)):
        for z in range(n):
            full=plain=sorted(range(len(m)))
            ps=[];qs=[];clauses=[]
            for p in rng.sample([p for p in range(len(m)) if p!=t and any(h.ANS[p][k]==h.ANS[t][k] for k in h.INFORMATIVE)],5):
                options=h.conspicuous(p,t,qs)
                if not options:continue
                q=rng.choice(options)
                plain=h.narrow(plain,p,q,qs,False)
                full=h.narrow(full,p,q,qs,True)
                clauses.extend([{q:h.ANS[p][q]},a.coord(p,q,set(qs))])
                ps.append(p);qs.append(q)
            compiled=a.merge(clauses)
            check=[k for k,v in enumerate(h.ANS) if k not in ps and all(v[j]==b for j,b in compiled.items())]
            assert t in full and full==check and set(full)<=set(plain)
            out[t,z]=(counts[full].mean(),counts[plain].mean(),len(full))
            info.update(records=1,pairs=len(ps),changed=int(full!=plain),exact=int(len(full)==1),rawExact=int(len(plain)==1),full=len(full),plain=len(plain))
    raw=np.zeros((len(m),16),dtype=np.int8)
    raw[:,:len(h.INFORMATIVE)]=m[:,h.INFORMATIVE]
    return out,raw,dict(info),h.INFORMATIVE
def obtain(top,physical,raw):
    counts=raw.sum(axis=1)
    y=np.zeros(len(top),dtype=np.int64)
    kind,i,j,t=CODE[physical].T
    for k in (0,1,2):
        z=np.flatnonzero(kind==k)
        L=top[z,i[z]]
        if k==0:y[z]=counts[L]>=t[z]
        if k==1:y[z]=counts[L]-counts[top[z,j[z]]]>=t[z]
        if k==2:y[z]=raw[L,t[z]]
    return y
def offers(rng,n,table,col):
    ii=rng.integers(len(table),size=(n,5))
    jj=rng.integers(table.shape[1],size=(n,5))
    if col==2:vals=rng.random((n,5))*10
    else:vals=table[ii,jj,col]
    order=vals.argsort(axis=1,kind='stable')
    top=np.take_along_axis(ii,order,axis=1)
    # Smaller masks. Equal-frequency bins computed on each unlabeled batch.
    order0=vals.min(axis=1).argsort(kind="stable")
    s=np.empty(n,dtype=int)
    s[order0]=np.arange(n)*5//n
    return top,s
def stages(table,raw,reward,seed,col,scale=1.0):
    key=np.r_[np.random.default_rng([seed,100]).permutation(Q),NONE]
    log=[];rank=None;menu=None
    for stage,base in enumerate(learner.SIZES):
        rng=np.random.default_rng([seed,stage,102])
        n=int(base*scale)
        top,s=offers(rng,n,table,col)
        if stage==0:
            q=rng.integers(Q+1,size=n)
        else:
            trial=np.column_stack((np.full(S,NONE),menu))
            q=trial[s,rng.integers(trial.shape[1],size=n)]
        b=obtain(top,key[q],raw)
        r=rng.integers(5,size=n) if not stage else rank[s,q,b]
        y=reward(top[np.arange(n),r],rng.random(n))
        if stage==0:
            rank,menu,rate,counts,hits=learner.first(s,q,b,r,y)
        else:
            menu,which,c,hit=learner.race(s,q,y,menu,[None,5,1,0][stage])
        log.append([n,np.bincount(s,minlength=5).tolist(),float(y.mean())])
    return rank,menu,key,rate,log
def minimal(family):
    result=[]
    for mask in sorted(set(family),key=lambda m:(len(m),sorted(m))):
        if all(not (z<=mask) for z in result):result.append(mask)
    return result
def analyze(m,indices):
    deltas=minimal([frozenset(map(int,np.flatnonzero(m[j]))) for j in indices])
    assert deltas
    covers=[frozenset()]
    for d in deltas:
        covers=minimal([x|{k} for x in covers for k in d])
    return [[sorted(d) for d in ds] for ds in (deltas,covers)]
def evaluate(model,table,raw,reward,seed,col,n=100000):
    rank,menu,key,rate,_=model
    rng=np.random.default_rng([seed,600])
    top,s=offers(rng,n,table,col)
    q=menu[s]
    phys=key[q]
    b=obtain(top,phys,raw)
    mix=b.copy()
    for g in range(S):
        wh=np.flatnonzero(s==g)
        mix[wh]=rng.permutation(b[wh])
    u=rng.random(n);ix=np.arange(n)
    a=rank[s,q,b];l=rank[s,q,mix];solo=rate[s].argmax(axis=1)
    trials={'learned':a,'silent':solo,'shuffle':l,'random':rng.integers(5,size=n),'smallest_est':np.zeros(n,dtype=int)}
    ans={};seen=set()
    for name,r in trials.items():
        pick=top[ix,r]
        y=reward(pick,u)
        ans[name]=int(y.sum())
        ans[name+"_seen"]=sorted(set(map(int,pick[y>0])))
        if name=='learned':
            seen=set(map(int,pick[y>0]))
            preview=np.column_stack((top,s,q,b,r,y))[:60].tolist()
    ans.update(n=n,asked=int((q!=NONE).sum()),policy=[(QUEST[k] if k!=NONE else None) for k in key[menu]],anonymous=menu.tolist())
    return ans,sorted(seen),preview
