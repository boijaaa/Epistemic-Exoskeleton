"""Construct examples for all one-digit multipliers. Python 3.10+, no dependencies."""
from lift import make, valid, bound, relation, relabel, generate
import argparse

def universal(b,m):
    assert 2<=m<b
    a=m+(b-m)%(2*m)
    q=(b-a)//m
    D=[None]*a
    R=set()
    for r in range(m):
        j=a-r if r else 0
        p=(r*(a-1)+m-1)//m
        D[j]=p
    rem=iter(sorted(set(range(a))-set(D)))
    D=[next(rem) if p is None else p for p in D]
    D=[p+q*((m*p+m-1)//a) for p in D]
    P=[[] for _ in range(m)]
    A=[set() for _ in range(b)]
    def take(r,i,j=None):
        if j is None:
            assert not A[i]
            g=[i]
        else:
            assert 0<j<i and A[i].isdisjoint(A[j])
            g=[i,j]
        for v in g:
            assert r not in A[v]
            A[v].add(r)
        P[r].append(g)
        R.add((r,D[i]))
    for t in range(m):
        for j in range(q):
            D.append((t+1)*a//m+t*q+j)
            i=len(D)-1
            parity=(i-a)%2
            take(parity,i)
            for r in reversed(range(2+parity,m,2)):
                d=2*(r//2)-1
                take(r,i,i-d)
    assert sorted(D)==list(range(b))
    for r,row in enumerate(P):
        row.append([i for i in range(b) if r not in A[i]])
        j=a-r if r else 0
        assert j in row[-1] and (m*D[j]+r)//b==r
        R.add((r,D[j]))
    F=relabel(P,D)
    valid(b,F,R)
    return F,R

def ub(b,m):
    a=m+(b-m)%(2*m)
    return 1+2*b*m-m-(b-a)*m//2

def build(b,m,force=False):
    """Use a proved strip where available, otherwise prefer the shorter valid construction."""
    assert 2<=m<b
    if not force and 9<=m<=40:
        P,R=generate(b,m)
        return P,R,'strip'
    P,R=universal(b,m)
    if m>40 and m<500 and not force:
        try:
            Q,S=generate(b,m)
        except ValueError:
            pass
        else:
            if sum(map(len,Q))>sum(map(len,P)):
                return Q,S,'strip'
    return P,R,'universal'

def show(w,b):
    if b<=36:
        return ''.join('0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ'[i] for i in reversed(w))
    return ' '.join(map(str,reversed(w)))

if __name__=='__main__':
    from visible import output
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('base',type=int)
    p.add_argument('multiplier',type=int)
    p.add_argument('--universal',action='store_true',help='use the unconditional construction')
    v=p.parse_args()
    b,m=v.base,v.multiplier
    if not 2<=m<b:p.error('requires 2 <= m < b')
    P,R,method=build(b,m,v.universal)
    w=make(b,P,R)
    print('base',b,'multiplier',m,'method',method)
    print('lower',relation(b,m),'example length',len(w),'gap',len(w)-relation(b,m))
    print('input ',show(w,b))
    print('output',show(output(b,m,w),b))
