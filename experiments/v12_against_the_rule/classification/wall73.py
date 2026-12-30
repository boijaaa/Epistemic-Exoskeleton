"""Exact finite directed graph test for the strip immediately inside the Rule 73 wall.
Bit zero is the leftmost (even) position of the strip. Python 3.10+.
"""
from pathlib import Path
import csv

def step(v):
    for j in range(7):v=~(v|(v>>1)|(v>>2))|((v>>1)&(v^(v>>2)))
    return v

def lift(S,w):
    # Extend by two cells on the left. The leftmost new cell is even.
    A={4*x+q for x in S for q in ([0,1,3] if w==2 or x&1 else [0,1])}
    mask=(1<<w)-1
    return {x:{z for q in ([0,2,3,6,7] if x&1 else [0,2,3]) if (z:=step(((0x7501<<w|x)<<3)|q)&mask) in A} for x in A}

def cycles(G,k):
    # for each vertex explore only cycles where that vertex is smallest
    keep=set();best=k+1
    for x in G:
        layer={x}; seen={x:0}; back={}
        for d in range(1,k+1):
            nh=set()
            for y in layer:
                for z in G[y]:
                    if z<x:continue
                    back.setdefault(z,[]).append(y)
                    if z==x:best=min(best,d)
                    if z not in seen:
                        seen[z]=d;nh.add(z)
            if not nh:break
            layer=nh
        layer={x}; marked=set()
        for d in range(1,k+1):
            layer={z for y in layer for z in back.get(y,()) if seen[z]+d<=k and z not in marked}
            if not layer:break
            keep.update(layer);marked.update(layer)
    return keep,best

def direct(G,k):
    # Slower independent implementation to check the minimum-vertex optimization.
    kept=set();best=k+1
    for x in G:
        cur={x}
        for j in range(1,k+1):
            cur={z for y in cur for z in G[y]}
            if x in cur:
                best=min(best,j);kept.add(x);break
            if not cur:break
    return kept,best

def check():
    assert sum(int(c)<<i for i,c in enumerate("10000000101011100"))==0x7501
    for x in range(1<<15):
        a=[x>>j&1 for j in range(15)]
        for i in range(7):
            a=[73>>(4*p+2*q+r)&1 for p,q,r in zip(a,a[1:],a[2:])]
        assert step(x)&1==a[0]
    rows=[]
    S={0};k=32
    for w in range(2,500,2):
        G=lift(S,w)
        S,p=cycles(G,k)
        if w<=16:assert direct(G,k)==(S,p)
        rows.append([w,len(G),len(S),p if S else 'none'])
        if not S:break
    assert w==498 and not S
    with Path(__file__).with_name('wall73.csv').open(encoding='utf-8', newline='') as f:
        saved = list(csv.reader(f))
    assert saved[0] == ['width','candidates','retained','shortest_up_to_32']
    assert saved[1:] == [list(map(str,row)) for row in rows]
    print('PASS. Width',w,'excludes cycles of lengths 1 through',k)
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    check()
