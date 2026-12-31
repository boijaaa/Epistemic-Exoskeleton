"""A superset of the arithmetic observations at tame bad places. No actual elliptic curve asserted."""
from fractions import Fraction as F
from pathlib import Path
from math import gcd
import random,json
base=Path(__file__).resolve().parents[1]
def prime(n):return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def make(seed,L,N,extra=False,slack=False):
    rng=random.Random(seed);out=[];truth=[]
    scale=11900 if extra else 4000
    primes=[x for x in range(scale,2*scale) if prime(x)]
    for t in range(N):
        n=rng.randrange(3,13)
        group=rng.choice(L)
        ls=[group]*n
        if t%2:
            b=rng.choice([q for q in L if q!=group])
            for j in rng.sample(range(n),rng.randint(1,n-1)):ls[j]=b
        tab=[];obj=[]
        for p,l in zip(rng.sample(primes,n),ls):
            a=rng.choice([k for k in range(1,55 if not extra else 139) if gcd(k,l)==1])
            e=rng.randint(1,20 if not extra else 32)
            r=rng.choice([k for k in range(1,5*l+1) if k*a%(2*l)==0 and k*e<=p-2])
            j=rng.randint(1,(l-1)//2)
            nu=F(j*j*a,2*l*e);m=int(nu)-(rng.randrange(7) if slack else 0)
            tab.append(list(map(str,[m,p,nu-m,j,e])))
            obj.append([l,a,r])
        out.append(dict(x=tab,y=int(len(set(ls))==1)));truth.append(obj)
    return out,truth
if __name__=='__main__':
    for name,s,L,N,ext,slack in [('train',98241,[5,7,11,13,17,19],480,False,False),('test',13371,[23,29,31,37,41,43],1000,True,False),('stress',9133,[47,53,59,61,67,71],1000,True,True)]:
        d,g=make(s,L,N,ext,slack)
        (base/('opaque' if name=='train' else 'data')/(name+'.json')).write_text(json.dumps(d,separators=(',',':')))
        (base/'data'/(name+'_hidden.json')).write_text(json.dumps(g,separators=(',',':')))
