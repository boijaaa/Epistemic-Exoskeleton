"""Exact recurrence certificates for 24 rules, and direct checks for the other 4."""
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
tables={int(k):v for k,v in json.loads((ROOT/'tables.json').read_text()).items()}

def bg(R,t):
    x=0
    for _ in range(min(t,2+t%2)):x=R>>(7*x)&1
    return x

def advance(A,v,i):
    u=[0]*len(A)
    for j,n in enumerate(v):
        for s in A[j][0][2*i:2*i+2]:u[s]+=n
    return u

def formula(R,k):
    if R==22:return 3*2**(k-1)
    if R in (105,150):return 3**k
    if R in (126,129,161):return 2**(k+1)
    if R in (167,181):return 2**(k-1)
    if R in (169,225):return k+2
    if R==182:return (2*4**k+7)//3-2**k
    return 2**k

def proof(R):
    p,c,A=tables[R]
    n=len(A)
    assert (p,c) in [(2,0),(4,-1),(4,1)]
    assert all(len(row)==2*p and all(0<=s<n for s in row) for row,_,_ in A)
    background=bg(R,1)
    assert bg(R,3)==background
    v=[(a^background)+(b^background) for _,a,b in A]
    if p==4:
        # After at least one time digit 1, adding any number >=1 of
        # zero time digits gives the same output sum on reachable states.
        Z=lambda vec:[sum(vec[j] for j in row[:2]) for row,_,_ in A]
        S=set(A[0][0][2:4])
        while True:
            enlarged=S|{j for i in S for j in A[i][0][2:4]}
            if S==enlarged:break
            S=enlarged
        U=set(S)
        while True:
            enlarged=U|{j for i in U for j in A[i][0][:2]}
            if U==enlarged:break
            U=enlarged
        assert all(Z(v)[i]==Z(Z(v))[i] for i in U)
        v=Z(v)
    x=[1]+[0]*(n-1)
    # The sum of the dimensions of the two linear representations
    # is at most n+3. Testing that many consecutive differences from 2 suffices.
    for k in range(1,n+5):
        x=advance(A,x,1)
        if p==2:x=advance(A,x,0)
        if k>=2:assert sum(a*b for a,b in zip(x,v))==formula(R,k)
    return n

def actual(R,times):
    # Direct simulation, LSB=leftmost cell. Outside the light cone the state is bg.
    out={}
    row=1;back=0
    for t in range(max(times)+1):
        if t in times:out[t]=row
        mask=(1<<(2*t+3))-1
        c=(row<<1)|back|(back<<(2*t+2))
        a=((c<<1)|back)&mask
        d=(c>>1)|(back<<(2*t+2))
        # Specialized updates for the long row check.
        if R==110:
            row=(c|d)&~(a&c&d)
        elif R==137:
            row=mask^(((mask^c)|(mask^d))&~((mask^a)&(mask^c)&(mask^d)))
        else:
            row=0
            for j in range(8):
                if R>>j&1:
                    row|=(a if j&4 else mask^a)&(c if j&2 else mask^c)&(d if j&1 else mask^d)
        back=(R>>(7*back))&1
    return out

P=34080
D=2880
def slices(t):
    return (8500-6*t)//71,(13499-6*t)//71+1

def walk110(R):
    t=3100
    assert P%32==P%213==P%240==0 and 71*D==6*P
    assert (P-D)*71==2080*(P//32) and D*71==1440*(P//240)
    rows=actual(R,[t,t+P,t+2*P])
    def seg(u,a,b):
        assert -u<=a<=b<=u
        return (rows[u]>>(a+u))&((1<<(b-a+1))-1)
    L,H=slices(t)
    A=seg(t,-t,L)
    B=seg(t,L+1,H-1)
    C=seg(t,H,t)
    X=seg(t+P,L-P+1,L-D)
    Y=seg(t+P,H-D,H-1)
    Z=seg(t+P,t+1,t+P)
    for k in range(3):
        u=t+k*P
        parts=[(A,t+L+1)]+[(X,P-D)]*k+[(B,H-L-1)]+[(Y,D)]*k+[(C,t-H+1)]+[(Z,P)]*k
        v=offset=0
        for x,h in parts:v|=x<<offset;offset+=h
        assert offset==2*u+1 and v==rows[u]
    print(R,'P =',P,'verified through',t+2*P)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    assert len(tables)==24
    for R in sorted(tables):
        n=proof(R)
        ts=[(4**k-1)//3 for k in range(2,7)]
        rows=actual(R,ts)
        for k,t in enumerate(ts,2):
            pop=rows[t].bit_count()
            assert (2*t+1-pop if bg(R,t) else pop)==formula(R,k)
        print(R,n,'OK')
    for R in (110,137):walk110(R)
    print('PASS')
