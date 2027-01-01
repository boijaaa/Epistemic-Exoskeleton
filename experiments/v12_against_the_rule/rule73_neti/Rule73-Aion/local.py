"""Distances j=1,2,... from the wall are packed with j=1 at the LSB."""
from functools import lru_cache
wall=int('10000000101',2)
def run7(z,n):
    for _ in range(7):
        n-=2
        a,b,c=z>>2,z>>1,z
        z=(~(a|b|c)|(b&(a^c)))&((1<<n)-1)
    return z
def move(x,n):
    return run7((x<<11)|wall,n+11)
def out(x,H,d=1):
    n=d+3*H
    x&=(1<<n)-1
    for _ in range(H):
        x=move(x,n);n-=3
    return x
def ok(x,n,p=1):
    # bit 0 = distance of parity p; any black odd site must have black neighbors
    for j in range(1-p,n,2):
        if x>>j&1 and ((j and not x>>(j-1)&1) or (j+1<n and not x>>(j+1)&1)):return False
    return True
def make():
    T=[]
    for p in range(2):
        sets=[[0]*(1<<k) for k in range(16)]
        for x in range(1<<15):
            if ok(x,15,p):
                y=run7(x,15)
                for k,arr in enumerate(sets): arr[x&((1<<k)-1)]|=1<<y
        T.append(sets)
    return T
T=make()
def dep(X,m):
    # Sufficient W_d forcing outputs 1..m in one step for this input.
    z=(X<<11)|wall; d=max(0,m-11)
    for j in range(m,0,-1):
        if j+3<=d:break
        x=(z>>(j-1))&32767
        right=j-11
        p=right%2
        assert T[p][15][x] in (1,2)
        for k in range(max(0,d-right+1),16):
            V=T[p][k][x&((1<<k)-1)]
            # the bit immediately outside the 15-bit cone can constrain its rightmost bit
            if k==0 and not p and (z>>(j-2)&1):V=T[p][1][1]
            if V in (1,2):
                d=max(d,right+k-1);break
    return d
def back(X,H,m=1):
    A=[m]
    for i in reversed(range(H)):
        m=dep(X[i],m)
        A.append(m)
    return A[::-1]
def distance(z):
    return (z&-z).bit_length()
def trace(x,n,H):
    R=[x&((1<<n)-1)]
    for _ in range(H):
        R.append(move(R[-1],n));n-=3
    return R
def front(A,B,n,H):
    # Reverse trace rooted at the first differing bit of each sampled pair.
    P=[]
    j=1
    for k in reversed(range(H)):
        x,y=A[k],B[k]
        l0=((x<<11)|wall)>>(j-1)&32767
        l1=((y<<11)|wall)>>(j-1)&32767
        assert run7(l0,15)!=run7(l1,15)
        lo=distance(l0^l1)+j-12
        P.append([k,lo,j,format(l0,'015b'),format(l1,'015b')])
        assert lo>=1
        j=lo
    return P[::-1]
