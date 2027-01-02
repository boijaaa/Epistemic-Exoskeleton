"""Adapted from boijaaa/Epistemic-Exoskeleton, v0.15 strips.py.
Replace each C_k (k >= 5) by H_k and F_k in even bases.
"""
from math import comb
def G(b,m):
    assert b%2 and 9<=m<b
    a=(m-2)//2
    c=(m-3)//2
    return m*(b//2)+3-comb(a-2,2)-comb(c-2,2)
def partition(b,m):
    k=b//2
    out=[]
    def row(L):
        flat=sum(L,[])
        assert len(flat)==len(set(flat)) and all(0<x<b for x in flat)
        out.append(L+[sorted(set(range(b))-set(flat))])
    row([[2*i-1,2*i] for i in range(1,k+1)])
    for s in (0,1):
        def A(i):return 2*i-1+s
        def B(i):return 2*i-s
        t=(m-2-s)//2
        row([[A(1),A(3)]]+[[A(i)] for i in range(1,k+1) if i not in (1,3)])
        for d in range(1,t+1):
            L=[[B(i),A(i+d)] for i in range(1,k-d+1)]
            if d==1:
                L.append([A(1)])
            elif d==2:
                L.append([A(1),A(2)])
            elif d==3:
                L.extend([[A(1),A(2),B(k)],[A(3)]])
            else:
                L.extend([[A(1),A(d)],[A(i) for i in range(2,d)]+[B(k-d+1)]])
            row(L)
    assert sum(map(len,out))==G(b,m)
    return out

def form(n):
 q=[[{0,2,4},*({i,i+5} for i in range(1,n-5,2)),{n-2},{n-4,n}],
    [{0,2},*({i,i+3} for i in range(1,n-3,2)),{n-2,n}],
    [{0,3,5},*({i,i+5} for i in range(2,n-6,2)),{n-5},{n-3},{1,n-1,n}],
    [{0,n},*({i,i+1} for i in range(1,n-1,2))],
    [{i,i+1} for i in range(0,n,2)],
    [{0,1,3},*({i,i+3} for i in range(2,n-2,2)),{n-1}],
    [{0,*range(1,n-1,2)},*({i} for i in range(2,n-6,2)),{n-3,n-1},{n-5,n}],
    [{0,*range(4,n,2)},*({i} for i in range(1,n-5,2)),{n},{2,n-4,n-2}]]
 return [[sorted(g) for g in L] for L in q]

def even9(n):
    assert n>=9 and n%2
    return form(n)+[[[0,2,4,6], [n-4], [n-6,n-2,n], *([j,j+7] for j in range(1,n-7,2))]]


def family(b,m):
    assert 9<=m<b
    if b%2:return partition(b,m)
    n=b-1
    F=even9(n)
    x,y,z=n-5,n-3,n-1
    if m>=10:
        F.append([[0,1,3,5,7,y],[x,z],*([i,i+7] for i in range(2,n-6,2))])
    for r in range(10,m):
        k=r//2
        d=2*k-1
        if r%2:
            F.append([[0,*range(1,2*k,2),x,y],
                      [v for v in range(n-2*k+3,n+1,2) if v not in (x,y)],
                      *([i,i+d]for i in range(2,b-d,2))])
        else:
            C=list(range(n,n-2*k,-2))
            H=[C[0],*C[2:-1]]
            F.append([[0,*range(2,2*k,2)],H,[C[1],C[-1]],
                      *([i,i+d]for i in range(1,b-d,2))])
    assert sum(map(len,F))==groups(b,m)
    return F

def groups(b,m):
    if b%2:return G(b,m)
    if m==9:return 9*(b//2)-2
    return 5*b-4+(m-9)//2+sum(b//2-r//2+2 for r in range(10,m))

def cut(m):
    return max(7,2*((m-1)//2)-1)

