"""Independent replay of the one-bit test. Python 3.12, NumPy 2.3.5."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
import math
from pathlib import Path
import random
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
ENGINE = HERE.parents[1] / 'v16_the_invisible_shift' / 'engine'
SEED = 3112026
PRIMES = (17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229)
UNITS = ((1,0),(0,1),(-1,0),(0,-1))


def install(path):
    """Use unmodified v0.16 functions, without writing inside the engine tree."""
    ar = path / 'Arise-Feedback' / 'arise'
    a1 = path / 'A1-3115'
    for src in ['sbase/core.py', 'nbase/core.py', 'nbase/nonlinear.py']:
        assert (ar/src).read_bytes() == (a1/src).read_bytes()
    sys.path[:0] = [str(ar),str(a1)]
    import policy
    import selectors_a1
    return policy,selectors_a1


def mul(z,w):
    x,y = z
    a,b = w
    return x*a-y*b,x*b+y*a


def power(z,n):
    r = (1,0)
    while n:
        if n%2:
            r = mul(r,z)
        n //= 2
        z = mul(z,z)
    return r


def norm(z):
    x,y = z
    return x*x+y*y


def make(a,b,u):
    """Keep the truth and the measured polynomial in separate tuples."""
    assert 0 < a < b and norm(u)==1
    t = mul(u,mul(power((3,2),a),power((3,-2),b)))
    x,y = mul(t,(-1-432*t[0],-432*t[1]))
    N = norm((x,y))
    assert y and N % (13**(a+b)) == 0 and (N//13**(a+b)) % 13
    # These three coefficients certify equality for *all* rational integer shifts.
    assert (1,-2*x,N) == (1,-2*x,norm((x,-y)))
    readings = tuple(norm((1-n*x,n*y)) for n in range(3))
    truth = (((x,y),(a,N//13**a)),((x,-y),(b,N//13**b)))
    return readings,truth


@lru_cache(None)
def fit(A):
    a,b,c = A
    assert a==1 and (c-2*b+a)%2==0
    N = (c-2*b+a)//2
    assert (N+1-b)%2==0
    x = (N+1-b)//2
    y = math.isqrt(N-x*x)
    assert y>0 and x*x+y*y==N
    return x,y,N


@lru_cache(None)
def hits(A,p):
    x,_,N = fit(A)
    x,N = x%p,N%p
    return tuple(int((1-2*x*n+N*n*n)%p==0) for n in range(1,17))


@lru_cache(None)
def request(A,p):
    x,_,N = fit(A)
    x,N = x%p,N%p
    return next((n for n,hit in enumerate(hits(A,p),1)
                 if hit and (2*N*n-2*x)%p),None)


def select(A,primes):
    for p in primes:
        n = request(A,p)
        if n is not None:
            return p,n
    return None


@lru_cache(None)
def orientation(p):
    assert p!=13 and p%4==1 and all(p%j for j in range(2,math.isqrt(p)+1))
    return min(j for j in range(p) if (1+j*j)%p==0)


def observe(z,p,n):
    """One bit from the labelled place; only this function needs the hidden z."""
    return (1-n*(z[0]+orientation(p)*z[1]))%p==0


@lru_cache(None)
def valuation(z):
    v = 0
    while True:
        x,y = z
        a,b = 3*x+2*y,3*y-2*x
        if a%13 or b%13:
            return v,norm(z)
        z = a//13,b//13
        v += 1


def candidates(A):
    x,y,_ = fit(A)
    return ((x,y),(x,-y))


def answer(A,p,n,bit):
    matched = [z for z in candidates(A) if observe(z,p,n)==bit]
    assert len(matched)==1
    return valuation(matched[0])


def directional(A,truth):
    """Separate control with one extra norm measurement in a non-real direction."""
    x,y,_ = fit(A)
    alpha = x,-y
    def measure(z):
        re,im = mul(alpha,z)
        return norm((1-re,im))
    decoder = {measure(z):valuation(z) for z in candidates(A)}
    assert len(decoder)==2 and max(decoder)-min(decoder)==4*y*y
    return all(decoder[measure(z)]==target for z,target in truth)


def evaluate(A,truth,q):
    if q is None:
        return False
    p,n = q
    return all(answer(A,p,n,observe(z,p,n))==target for z,target in truth)


def training_specs():
    rows = [(a,b,u) for a,b in combinations(range(1,36),2) for u in UNITS]
    return random.Random(SEED).sample(rows,2200)


def datasets():
    return {
        'original': [(6,6+30*k,UNITS[0]) for k in range(1,65)],
        'changed': [(42+6*i,42+6*i+30*(1+i%3),UNITS[i%4]) for i in range(128)]
    }


def table(ar,items):
    obs=[]
    for A,menu in items:
        H = [hits(A,p) for p in menu]
        obs.append({'raw':''.join(''.join(map(str,h)) for h in H),
                    'a':ar.join([sum(h) for h in H]),
                    'b':ar.join([sum(h[:4]) for h in H])})
    order,_ = ar.rank_b(obs)
    counts,raw = ar.read_a(obs)
    return order,np.take_along_axis(counts,order,axis=1),raw[np.arange(len(obs))[:,None],order]


def train(ar):
    rng = random.Random(SEED+1)
    trained=set()
    covered=dict.fromkeys(PRIMES,0)
    obs,action,reward = [],[],[]
    for i,spec in enumerate(training_specs()):
        A,_ = make(*spec)
        assert A not in trained
        trained.add(A)
        menu = rng.sample(PRIMES,5)
        obs.append((A,menu))
        pick=rng.randrange(5)
        action.append(pick)
        reward.append(int(request(A,menu[pick]) is not None))
        for p in PRIMES:
            if request(A,p) is not None:
                covered[p] |= 1<<i
    order,counts,raw = table(ar,obs)
    ranks = (order==np.array(action)[:,None]).argmax(axis=1)
    return ar.learn_group(counts,raw,ranks,np.array(reward)),covered,trained


def compare(ar,a1,model,covered,trained,specs,rng):
    data=[make(*s) for s in specs]
    trials=[(A,rng.sample(PRIMES,5)) for A,_ in data]
    order,counts,raw = table(ar,trials)
    branches = np.zeros(len(trials),dtype=int)
    prop=model['proposal']
    if model['ask']:
        branches = next(v for q,v in ar.questions(counts,raw) if q==prop['question'])
    totals=Counter()
    hist=Counter()
    for i,((A,menu),(_,truth)) in enumerate(zip(trials,data,strict=True)):
        assert A not in trained
        trained.add(A)
        # Every test polynomial has two distinct targets; any fixed guess misses one.
        observed = [valuation(z) for z in candidates(A)]
        assert sorted(observed)==sorted(t for _,t in truth)
        totals['aggregate_only']+=int(all(observed[0]==t for _,t in truth))
        totals['directional']+=int(directional(A,truth))
        sel=select(A,PRIMES)
        if sel is not None:
            p,n=sel
            hist[p]+=1
            unordered = [sorted((observe((x,y),p,n),observe((x,-y),p,n)))
                         for (x,y),_ in truth]
            assert unordered==[[False,True],[False,True]]
            # Both labelled responses become one observation after sorting.
            targets = {t for _,t in truth}
            assert len(targets)==2
            totals['unlabelled']+=int(len(set(map(tuple,unordered)))==len(targets))
            totals['flipped_label']+=int(all(answer(A,p,n,not observe(z,p,n))==t
                                                 for z,t in truth))
        sets=[covered[p] for p in menu]
        gains=tuple(x.bit_count() for x in sets)
        overlap=tuple((sets[j]&sets[k]).bit_count() for j,k in a1.PAIRS)
        (linear,joint),_=a1.engines(model['n'],gains,overlap)
        solo=model['solo']
        chosen=prop['ranks'][int(branches[i])] if model['ask'] else solo
        policies={'all':PRIMES, 'menu':menu, 'first':menu[:1], 'first_two':menu[:2],
                  'arise_solo':[menu[order[i,solo]]],
                  'arise_feedback':[menu[order[i,chosen]]],
                  'a1_sum':[menu[k] for k in linear],
                  'a1_overlap':[menu[k] for k in joint]}
        for label,ps in policies.items():
            q=select(A,ps)
            if q:
                assert evaluate(A,truth,q)
            totals[label]+=int(q is not None)
    assert totals['all']==sum(hist.values())
    return dict(pairs=len(trials),success=dict(totals),first_prime_counts=dict(hist))


def run(path):
    ar,a1=install(path)
    model,covered,seen=train(ar)
    rng=random.Random(SEED+2)
    results={name:compare(ar,a1,model,covered,seen,specs,rng)
             for name,specs in datasets().items()}
    assert len(seen)==2200+64+128
    proposal=model['proposal']
    return dict(seed=SEED,training=model['n'],solo_rank_zero_based=model['solo'],
                asked=model['ask'],question=proposal['question'],
                ranks_zero_based=proposal['ranks'],results=results)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE')
    ap=argparse.ArgumentParser()
    ap.add_argument('--check',action='store_true')
    ap.add_argument('--engine',type=Path,default=ENGINE)
    opt=ap.parse_args()
    s=json.dumps(run(opt.engine.resolve()),indent=2,sort_keys=True)+'\n'
    if opt.check:
        if (HERE/'results.json').read_bytes()!=s.encode():
            raise SystemExit('split results mismatch')
        print('split/results.json OK')
    else:
        print(s,end='')
