"""Exact tests of rational and integral shifts. Python 3.10+, stdlib only."""
from capture import ONE, power, scale, mul, norm, sub, quadratic_cases, quartic_cases, gcd_norm
from pathlib import Path
from math import gcd, prod
from fractions import Fraction as Q
import json, argparse

I = (0, 1)
pi, bar = (3, 2), (3, -2)

def valuation(z, w):
    assert z != (0, 0)
    k = 0
    while True:
        a,b = mul(z, (w[0],-w[1]))
        if a%norm(w) or b%norm(w):
            return k
        z = a//norm(w), b//norm(w)
        k += 1

def disc(t):
    return scale(-1,mul(t,sub(ONE,scale(-432,t))))

def extract(N, B):
    return gcd(N, pow(B,N,N))

def from_positive(samples,degree):
    T=range(degree+1)
    h=sum(Q(samples[n],prod(n-m for m in T if m!=n)) for n in T)
    assert h.denominator==1 and h>0
    return h.numerator

def read(b, shift):
    # J=1/b. J-shift has denominator b at every pole.
    x = sub(ONE, mul(b,shift))
    assert gcd_norm(x,b)==1
    return norm(x)

def gaussian_reconstruct(a0,a1,a2,ai):
    assert a0 == 1
    assert (a2 - 2*a1 + a0) % 2 == 0
    N = (a2 - 2*a1 + a0)//2
    x2, y2 = N+1-a1, ai-N-1
    assert not (x2%2 or y2%2)
    z = x2//2, y2//2
    assert norm(z) == N
    return z

def probe(b):
    return gaussian_reconstruct(*(read(b,a) for a in ((0,0),ONE,(2,0),I)))

def pair(k):
    # For any k>=1, conjugation interchanges the two places over 13.
    assert norm(pi)==norm(bar)==13 and gcd_norm(pi,bar)==1
    t = mul(power(pi,6),power(bar,6+30*k))
    b,c = disc(t),disc((t[0],-t[1]))
    assert c==(b[0],-b[1]) and b!=c and norm(b)==norm(c)
    assert read(b,I)!=read(c,I)
    rows=[]
    for x in (b,c):
        u,v = valuation(x,pi),valuation(x,bar)
        assert u%6==v%6==0 and u%10==v%10==6
        assert norm(x)%13**(u+v)==0 and (norm(x)//13**(u+v))%13
        N = from_positive([read(x,(n,0)) for n in range(3)],2)
        assert N == norm(x)
        coeff = (1,-2*x[0],N)  # N(1-n*b) for every integer n
        for n in (0,1,2,3,96,10**12):
            assert read(x,(n,0))==coeff[0]+n*(coeff[1]+n*coeff[2])
        assert extract(N,13)==13**(u+v)
        assert N//extract(N,13) * 13**v == N//13**u
        assert probe(x)==x
        rows.append(dict(ord_pi=u,ord_bar=v,A_i=read(x,I),coefficients=coeff))
    assert rows[0]['coefficients']==rows[1]['coefficients']
    assert [r['ord_pi'] for r in rows]==[6,6+30*k]
    return rows

def audit():
    n2=0
    for (p,A,u,v),B,C,N,samples in quadratic_cases():
        b=disc(scale(p**A,(u,v)))
        assert norm(b)==N and probe(b)==b
        measured=from_positive(samples,2)
        assert N==measured
        assert extract(measured,p)==p**(2*A) and measured//extract(measured,p)==B*C
        n2+=1
    n4=0
    for (p,A,u,v,a),B,C,N,samples in quartic_cases():
        measured=from_positive(samples,4)
        assert N==measured
        assert extract(measured,p)==p**(4*A) and measured//extract(measured,p)==B*C
        n4+=1
    assert (n2,n4)==(600,576)
    # For the recorded quartics the conjugate Gaussian factors over 5
    # both lie outside S, so this checks rational separation only.
    rows=pair(1)
    for k in range(2,21):
        pair(k)
    return {'disjoint_recovered':{'degree_two':n2,'degree_four':n4},
            'degree_two_reconstructed':n2,'fixed_S':'(3+2i)',
            'split_13_pairs':20,'equal_all_integer_shifts':20,
            'separated_by_i':20,'first_pair':rows,'selected_ratio':13**30}

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    ap=argparse.ArgumentParser()
    ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    s=json.dumps(audit(),sort_keys=True,indent=2)+'\n'
    if args.check:
        if Path(__file__).with_suffix('.json').read_bytes()!=s.encode():
            raise SystemExit("split.json mismatch")
        print('split.json OK')
    else:
        print(s,end='')
