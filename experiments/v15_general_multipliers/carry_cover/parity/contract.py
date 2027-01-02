"""Independent tests of the matching recursion and parity of edge comparisons.
Input masks encode nonempty subsets. Groups are distinguishable by their list
indices even after contraction. Nothing below assumes a row decomposition.
Run from this directory, Python 3.10 or later without -O.
"""
from collections import Counter
from functools import lru_cache
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from random import Random

def bits(x):
    while x:
        yield x&-x
        x&=x-1

def endpoints(V,m,a):
    assert V.bit_count()==a+1 and m+1>=1<<a
    return tuple(sorted([j for j in range(1,V) if j&V==j]+[V]*(m+1-(1<<a))))

def cap(V,m,a):
    return m-1+(1<<a)+(V.bit_count()-1-a)*(m//2)

def validate(V,m,a,H):
    assert m%2==0 and len(H)==cap(V,m,a)
    assert all(0<g<=V and g&V==g for g in H)
    assert all(sum(bool(g&p) for g in H)==m for p in bits(V))

def direct(V,m,H):
    if V.bit_count()>6:
        query=' '.join(str(g) for g in [V,m,len(H),*H])+'\n'
        return int(subprocess.check_output([binary],input=query,text=True))
    """Count normalized namings by exact cover, anchoring a point with large blocks."""
    anchor=max(bits(V),key=lambda p:sum(g.bit_count()**2 for g in H if g&p))
    pins=[g for g in H if g&anchor]
    assert len(pins)==m
    free=[g for g in H if not g&anchor]
    C=[[]for _ in range(len(free)+V.bit_length()*m)]
    def slots(c,g):
        return [len(free)+(p.bit_length()-1)*m+c for p in bits(g)]
    for i,g in enumerate(free):
        for c,a in enumerate(pins):
            if a&g:continue
            J=[i]+slots(c,g)
            row=sum(1<<j for j in J)
            for j in J:C[j].append(row)
    mask=(1<<len(free))-1
    for c,a in enumerate(pins):
        mask|=sum(1<<j for j in slots(c,V^a))
    @lru_cache(maxsize=15000)
    def visit(R):
        if not R:return 1
        best=None
        for x in bits(R):
            q=[r for r in C[x.bit_length()-1] if r&R==r]
            if not q:return 0
            if best is None or len(q)<len(best):
                best=q
                if len(q)==1:break
        return sum(visit(R^r) for r in best)
    result=visit(mask)
    visit.cache_clear()
    return result

def pairings(L):
    if not L:
        yield ()
        return
    x=L[0]
    for i in range(1,len(L)):
        y=L[i]
        if not (x&y) and x|y:
            for rest in pairings(L[1:i]+L[i+1:]):
                yield (x|y,)+rest

def next_states(H,p):
    U=tuple(g for g in H if not g&p)
    for M in pairings([g^p for g in H if g&p]):
        yield tuple(sorted(U+M))

def paths(V,m,a,H,order):
    """Number of terminal routes, counted with multiplicity."""
    validate(V,m,a,H)
    assert len(order)==V.bit_count()-a-1 and set(order)<=set(bits(V))
    assert len(set(order))==len(order)
    if not order:return int(H==endpoints(V,m,a))
    return sum(paths(V^order[0],m,a,T,order[1:]) for T in next_states(H,order[0]))

def families():
    yield 15,6,2,(1,2,3,4,5,6,9,10,11,12,13,14)
    yield 31,8,3,(1,2,4,5,6,7,8,10,11,12,15,16,17,18,20,21,24,25,26)
    yield 31,10,3,(1,2,3,4,5,7,8,9,10,11,12,14,16,17,18,20,21,22,25,26,28,31)
    rng=Random(182)
    for m,a in [(4,2),(6,2),(8,3),(10,3)]:
        for rep in range(12):
            V=(1<<(a+1))-1
            H=endpoints(V,m,a)
            for i in range(1 if m>=8 else 2):
                arr=list(H)
                rng.shuffle(arr)
                v=V+1
                new=arr[m//2:]
                for g in arr[:m//2]:
                    x=rng.randrange(g+1)&g
                    new.extend([v|x,v|(g^x)])
                H=tuple(sorted(new))
                V|=v
            yield V,m,a,H

def read(name):
    lines=Path(__file__).with_name(name).read_text().strip().splitlines()
    rows=[[sum(1<<int(x,12)for x in g)for g in line.split()]for line in lines]
    assert all(sum(r)==4095 and sum(g.bit_count()for g in r)==12 for r in rows)
    return rows

def comparison(H,U):
    """One or two independent splits; report equal/different parity profile."""
    C=[]
    for mask in range(1<<len(U)):
        new=H.copy()
        for i,(g,h) in enumerate(U):
            assert g in new and g&h==h and 0<h<g
            if mask>>i&1:
                new.remove(g);new.extend([h,g^h])
        C.append(direct(4095,8,new))
    exact=[sum((-1)**(m.bit_count()-j.bit_count())*C[j] for j in range(len(C)) if j&m==j)
           for m in range(len(C))]
    assert all(x%2==1 for x in exact)
    return exact

def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    total=Counter()
    for V,m,a,H in families():
        n=direct(V,m,H)
        for order in (list(bits(V)),list(bits(V))[::-1]):
            q=paths(V,m,a,H,order[:V.bit_count()-a-1])
            assert n%2==q%2
            total[(m,n%2)]+=1
    print('Terminal checks by (m, normalized parity):',sorted(total.items()))
    for name in ['good.txt','bad.txt']:
        H=sum(read(name),[])
        n=direct(4095,8,H)
        print(name,'count',n,flush=True)
        if name=='good.txt':
            assert n==1
            U=[(g,g&-g)for g in H[-5:]if g.bit_count()>1][:2]
            print('Two split positions, pattern counts',comparison(H,U),flush=True)
        for p in [1,2]:
            nc=Counter()
            for X in next_states(H,p):
                count=direct(4095^p,8,X)
                nc[count%2]+=1
            assert nc[1]%2==n%2
            print('At',p.bit_length()-1,'even and odd children',nc[0],nc[1],flush=True)
if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/'count'
        subprocess.run(['g++','-std=c++17','-O3',Path(__file__).with_name('count.cpp'),'-o',binary],check=True)
        main()
