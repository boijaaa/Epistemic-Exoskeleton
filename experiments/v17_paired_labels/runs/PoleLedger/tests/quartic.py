"""Reconstruct in Q(i,sqrt(2)), using an integral Q-basis (not maximal)."""
from capture import quartic_cases, mul, power, sub, scale, norm, ONE
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import argparse,json
T=range(5)
ZERO=(0,0)
# A pair (x,y) means x+sqrt(2)y with Gaussian coordinates.
# basis (1,i,sqrt(2),i*sqrt(2)), product c=-2.
DIR=(((-2,0),ZERO), ((0,2),ZERO), (ZERO,(-1,0)), (ZERO,(0,1)))
GRAM=(4,-4,8,-8)

def norm4(x,y):
    return norm(sub(mul(x,x),scale(2,mul(y,y))))

def samples(a,b,u):
    r,s=u
    return [norm4(sub((a,1),scale(n,mul(b,r))),sub(ONE,scale(n,mul(b,s)))) for n in T]

def coefficients(row):
    parts=[Q(row[n],prod(n-j for j in T if j!=n)) for n in T]
    return sum(parts),-sum((sum(T)-n)*parts[n] for n in T)

def decode(ordinary,measurements):
    N,_=coefficients(ordinary)
    traces=[]
    for direction,row in zip(DIR,measurements,strict=True):
        leading,c3=coefficients(row)
        assert leading==N*norm4(*direction)>0
        traces.append(-c3/leading)
    return N,tuple(-2*t/g for t,g in zip(traces,GRAM,strict=True))

def audit():
    count=0
    for (p,A,u,v,a),B,C,N,table in quartic_cases():
        b=scale(p**A,mul(power((2,1),u),power((2,-1),v)))
        standard=samples(a,b,(ONE,ZERO))
        assert standard==[table[n] for n in T]
        got,coords=decode(standard,[samples(a,b,d) for d in DIR])
        assert got==N==p**(4*A)*B*C
        assert mul(b,coords[:2])==(a,1)
        assert mul(b,coords[2:])==ONE
        count+=1
    assert count==576
    return dict(reconstructed=count,degree=4,ordinary_nodes=list(T),
                directions=DIR,trace_pairing_diagonal=GRAM,
                distinct_probes=len({(scale(n,r),scale(n,s)) for r,s in (DIR+((ONE,ZERO),)) for n in T}))

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE.')
    ap=argparse.ArgumentParser()
    ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    s=json.dumps(audit(),indent=2,sort_keys=True)+'\n'
    if args.check:
        if Path(__file__).with_suffix('.json').read_bytes()!=s.encode():
            raise SystemExit('quartic.json mismatch')
        print('quartic.json OK')
    else:
        print(s,end='')
