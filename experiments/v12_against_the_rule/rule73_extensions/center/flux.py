"""Rule 73 moving-frame parity obstruction. Only Python's standard library.
Usage: python flux.py path/to/rule73_joint/materials/conspiracy.csv
"""
from pathlib import Path
from math import gcd, lcm
from itertools import product
import csv,sys

def tick(l,c,r):
    return c-1 if c else 1+((l==0)^(r==0))

def cycle(s):
    w=tuple(map(int,s));n=len(w)
    A=[w]
    while True:
        w=tuple(tick(w[i-1],w[i],w[(i+1)%n]) for i in range(n))
        if w==A[0]:return A
        assert w not in A
        A.append(w)

def parity(A,p,d):
    # Departure at T=0, cut b=-1, arrival T=p, cut b=d-1.
    n,q=len(A[0]),len(A)
    f=sum(w[-1]==w[0]==0 for w in A)
    f=f*(p//q)+sum(w[-1]==w[0]==0 for w in A[:p%q])
    a=A[p%q]
    return (f+sum(a)*(d//n)+sum(a[:d%n]))%2

def returning(A,p,d):
    n,q=len(A[0]),len(A)
    return all(A[p%q][(i+d)%n]==A[0][i] for i in range(n))

def direct(A,p,d):
    # Independent path. Move 7 times vertically, then 2 to the right.
    n,q=len(A[0]),len(A)
    value=0
    assert p==7*(d//2)
    for k in range(p//7):
        b=2*k-1;t=7*k
        for s in range(t,t+7):
            w=A[s%q]
            value^=int(w[b%n]==w[(b+1)%n]==0)
        w=A[(t+7)%q]
        value^=(w[(b+1)%n]+w[(b+2)%n])%2
    return value

def wall():
    # The known six clocks around the right wall. Site 0 is h+1=2m.
    # Neighbor fire bits may be entirely arbitrary at the outer ports.
    S={(tuple([0,0,0,1,1,2]),0)}
    for t in range(7):
        nextS=set()
        for w,v in S:
            for a,b in product(range(2),repeat=2):
                if t==0 and a==0:continue
                u=(a,)+w+(b,)
                y=tuple(tick(u[i-1],u[i],u[i+1]) for i in range(1,7))
                nextS.add((y,v^int(w[1]==w[2]==0)))
        S=nextS
    assert {v for _,v in S}=={1}

def run(table):
    assert __debug__
    for l,c,r in product(range(3),repeat=3):
        assert (c+tick(l,c,r)+1+(l==c==0)+(c==r==0))%2==0
    wall()
    records=list(csv.DictReader(Path(table).open(encoding="utf-8")))
    assert len(records)==126
    output=csv.writer(sys.stdout,lineterminator='\n')
    output.writerow(['id','word','joint_open','a0','F','required_p_multiple'])
    changed=[]
    for z in records:
        A=cycle(z['clock_word'])
        n,q=len(A[0]),len(A)
        assert len(A)==int(z['period'])
        m=lcm(n//gcd(n,8),q//gcd(q,28))
        a0=next(a for a in range(1,m+1) if returning(A,28*a,8*a))
        assert m%a0==0
        f=parity(A,28*a0,8*a0)
        assert direct(A,28*a0,8*a0)==f
        assert parity(A,56*a0,16*a0)==0
        output.writerow([z['id'],z['clock_word'],z['joint_open'],a0,f,28*a0*(f+1)])
        if z['joint_open']=='1' and f:changed.append(int(z['id']))
    print('remaining with stronger conditions:',changed,file=sys.stderr)
if __name__=='__main__':
    run(sys.argv[1] if len(sys.argv)>1 else Path(__file__).parent/'conspiracy.csv')
