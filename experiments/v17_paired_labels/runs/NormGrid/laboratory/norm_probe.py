"""Independent blind test. Run from the laboratory directory with python -B norm_probe.py."""
from pathlib import Path
from itertools import product
import sys, random, json, math
import numpy as np
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'lab'))
import search as sec
TRAIN=(2,3,5,6,7,10,11,13,14,15,17,19,21,22)
TEST=(23,26,29,30,31,33,34,35,37,38,39,41,42,43,46,47)
PRIMES=(3,5,7,11)
K=tuple(range(18,89,2))
GRID=[(x,h) for h in (4,8,16,24,32,40,48) for x in range(0,97-2*h,4)]
NAMES=('replay','match','no_history')
M=np.array([[int(c>j) for c in triple for j in range(4)] for triple in product(range(5),repeat=3)],dtype=np.int8)
def up(x):
    # Upper endpoint after retaining four most significant bits of a positive integer.
    k=max(0,x.bit_length()-4)
    return (((x-1)>>k)+1)<<k

def worlds(seed,N,pop):
    g=random.Random(seed)
    inert={p:[m for m in pop if pow(m,(p-1)//2,p)==p-1] for p in PRIMES}
    ids=np.empty((N,5),dtype=int)
    wins=np.empty((N,5),dtype=np.int8)
    simple=np.empty_like(wins); uniform=np.empty_like(wins)
    feasible=np.empty(N,dtype=bool)
    fixed=np.empty(N,dtype=np.int8)
    examples=[]
    for i in range(N):
        p=g.choice(PRIMES); m=g.choice(inert[p]); A=g.choice((6,12)); L=g.choice((5,7,11,13,17,19))
        k=g.choice(K); C=1<<k # e^(2 Gamma), a publicly postulated lower budget, independent of the norm.
        Q=p**A
        a=g.randrange(0,97*Q)
        if a%p==0:a+=1
        b=g.randint(1,6)
        feasible[i]=Q**2<=C
        assert A%6==0 and math.gcd(A,L)==math.gcd(a,p)==1
        static=[up(abs((a-Q*n)**2-m*(b*Q)**2)) for n in (0,48,96)]
        fixed[i]=(static[0]+2*static[1]+static[2]<=2*48**2*C)
        assert not fixed[i] or feasible[i]
        for j,(x,h) in enumerate(g.sample(GRID,5)):
            norms=[abs((a-Q*n)**2-m*(b*Q)**2) for n in (x,x+h,x+2*h)]
            assert min(norms)>0
            U=list(map(up,norms))
            H=h*h*C
            c=[(16*z>H)+(4*z>H)+(z>H)+(z>4*H) for z in norms]
            ids[i,j]=25*c[0]+5*c[1]+c[2]
            value=U[0]+2*U[1]+U[2]
            assert value>=2*(Q*h)**2
            wins[i,j]=value<=2*H
            simple[i,j]=4*max(U)<=H
            uniform[i,j]=2*max(U)<=H
            if len(examples)<3 and wins[i,j] and not uniform[i,j]:
                examples.append(dict(p=p,m=m,A=A,L=L,a=a,b=b,k=k,x=x,h=h,U=U,classes=c,left=value,right=2*H))
    assert np.all(wins>=uniform) and np.all(uniform>=simple) and np.all(wins<=feasible[:,None])
    return ids,wins,simple,uniform,feasible,examples,fixed

def observe(ids,history,mode,rg):
    n=len(ids)
    sample=rg.integers(history.shape[1],size=ids.shape)
    est=history[ids,sample,mode] if mode!=2 else rg.random(ids.shape)*12
    order=np.argsort(est,axis=1,kind='stable')
    top=np.take_along_axis(ids,order,axis=1)
    # As in search.offers, equal-frequency bins from each unlabeled batch.
    s=np.empty(n,dtype=int)
    s[est.min(1).argsort(kind="stable")]=np.arange(n)*5//n
    return order,top,s

def fit(ids,rewards,history,raw,mode,seed):
    key=np.r_[np.random.default_rng(seed).permutation(480),480]
    sizes=sec.learner.SIZES
    for t,n in enumerate(sizes):
        rg=np.random.default_rng([seed,t,101])
        rows=rg.integers(len(ids),size=n)
        order,top,s=observe(ids[rows],history,mode,rg)
        if t==0:
            q=rg.integers(481,size=n)
        else:
            menu0=np.column_stack((np.full(5,480),menu))
            q=menu0[s,rg.integers(menu0.shape[1],size=n)]
        b=sec.obtain(top,key[q],raw)
        r=rg.integers(5,size=n) if t==0 else rank[s,q,b]
        win=rewards[rows,order[np.arange(n),r]]
        if t==0:
            rank,menu,rate,_,_=sec.learner.first(s,q,b,r,win)
        else:
            menu,*_=sec.learner.race(s,q,win,menu,[None,5,1,0][t])
    return key,rank,menu,rate

def choose(ids,history,raw,mode,model,seed):
    key,rank,menu,rate=model
    rg=np.random.default_rng([seed,701])
    order,top,s=observe(ids,history,mode,rg)
    q=menu[s]; b=sec.obtain(top,key[q],raw)
    mixed=b.copy()
    for f in range(5):
        w=np.flatnonzero(s==f)
        mixed[w]=rg.permutation(b[w])
    r={'learned':rank[s,q,b],'silent':rate[s].argmax(1),'shuffled':rank[s,q,mixed],'first_est':np.zeros(len(ids),dtype=int)}
    desc=[dict(state=z,n=int(sum(s==z)),question=sec.QUEST[k] if k!=480 else None,branches=rank[z,menu[z]].tolist()) for z,k in enumerate(key[menu])]
    return {label:order[np.arange(len(ids)),ii] for label,ii in r.items()},desc

def summarize(a,b):
    x=a.astype(float)-b
    d=float(100*x.mean()); c=float(196*x.std(ddof=1)/len(x)**0.5)
    return dict(only_a=int(sum(x>0)),only_b=int(sum(x<0)),pp=d,ci95=[d-c,d+c])
def main():
    hist,raw,stats,inf=sec.history(M,18108,n=48)
    assert inf==list(range(12))
    print('history',stats,flush=True)
    test_hist,raw2,test_stats,_=sec.history(M,18109,n=48)
    assert np.array_equal(raw,raw2)
    tr=worlds(3001,48000,TRAIN)
    te=worlds(3002,80000,TEST)
    # Withhold all test outcome arrays from action selection.
    ids=te[0]
    scores={'random_first':np.zeros(len(ids),dtype=int),'min_count':raw.sum(1)[ids].argmin(1)}
    bins=np.array(list(product(range(5),repeat=3)))
    scores['coarse_weighted']=((4**bins)@[1,2,1])[ids].argmin(1)
    decisions={}
    for mode,name in enumerate(NAMES):
        model=fit(tr[0],tr[1],hist,raw,mode,18177)
        acts,decisions[name]=choose(ids,test_hist,raw,mode,model,18177)
        scores.update({name+'_'+key:v for key,v in acts.items()})
        print('trained',name,flush=True)
    _,wins,simple,uniform,feasible,examples,fixed=te
    ix=np.arange(len(ids))
    ys={name:wins[ix,idx] for name,idx in scores.items()}
    ys["fixed_0_48_96"]=fixed
    ref=scores['replay_learned']
    for name,v in [('pigeonhole',simple),('uniform',uniform)]:ys[name+'_same_pick']=v[ix,ref]
    pairs=[('replay_learned',b) for b in ('replay_silent','replay_shuffled','match_learned','no_history_learned','random_first','coarse_weighted','pigeonhole_same_pick','uniform_same_pick')]
    pairs.extend([("no_history_learned","no_history_silent"),("no_history_learned","no_history_shuffled"),("replay_learned","fixed_0_48_96")])
    result=dict(history=stats,test_history=test_stats,n=len(ids),train_n=len(tr[0]),fit_n=sec.learner.SIZES,feasible=int(feasible.sum()),any_cert=int(wins.any(1).sum()),mixed=int((wins.any(1)&~wins.all(1)).sum()),hits={k:int(v.sum()) for k,v in ys.items()},contrasts={a+' vs '+b:summarize(ys[a],ys[b]) for a,b in pairs},policy=decisions,examples=examples)
    (D/'norm_results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('policy','examples')},indent=1),flush=True)
if __name__=='__main__':main()
