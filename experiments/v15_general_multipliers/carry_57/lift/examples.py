"""Pair rows, choose one representative per group, then read an Euler tour.
Uniqueness is checked separately by defects.cpp. Run without -O.
Adapted from Carry-Lean balance.py and visible.py, which use the v0.15 Euler tour.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json
import sys

if not __debug__:
    raise RuntimeError("Use ordinary Python with assertions enabled.")


def select(b, left, right, reserved):
    """Keep a connected spanning unicyclic subgraph containing reserved."""
    v = len(left) + len(right)
    assert v <= b and len(reserved) <= 2
    endpoints = [[] for _ in range(b)]
    for node, group in enumerate(left + right):
        for z in group:
            endpoints[z].append(node)
    parent = list(range(v))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    used, extra = set(), False
    for z in sorted(reserved) + sorted(set(range(b)) - reserved):
        i, j = map(root, endpoints[z])
        if i != j:
            parent[i] = j
            used.add(z)
        elif not extra:
            extra = True
            used.add(z)
    assert reserved <= used and len(used) == v
    assert len({root(i) for i in range(v)}) == 1, "disconnected pair"
    # Find the direction of the edges by matching each vertex to one edge.
    owner = {}
    def dfs(i, seen):
        for z in left_right[i]:
            if z in seen or z not in used:
                continue
            seen.add(z)
            if z not in owner or dfs(owner[z], seen):
                owner[z] = i
                return True
        return False
    left_right = left + right
    for i in range(v):
        assert dfs(i, set())
    return {z:int(i>=len(left)) for z,i in owner.items()}, set(range(b))-used


def assign(b, partition):
    m = len(partition)
    assert 4 <= m <= b and b % 2 == m % 2 == 0
    F = sorted(partition, key=len)
    assert all(sorted(sum(row,[])) == list(range(b)) and all(row) for row in F)
    deficits = [b//2 - len(r) for r in F]
    assert min(deficits) >= 0 and sum(deficits) <= 4
    assert max(deficits) <= 1 or deficits[:3] == [2,1,1]
    reps, skip, used = set(), {}, set()
    pairs = range(0, m, 2)
    for r in sorted(pairs, key=lambda r: sum(deficits[r:r+2])):
        d = sum(deficits[r:r+2])
        own, skip[r] = select(b,F[r],F[r+1],used if d else set())
        assert len(skip[r]) == d and used.isdisjoint(skip[r])
        used.update(skip[r])
        reps.update((r+v,z) for z,v in own.items())
    # Missing targets have multiplicities given by the group deficits.
    targets = []
    for r in pairs:
        targets.extend((r,t) for t in [r,r+1] for _ in range(deficits[t]))
    perm = {}
    for r,t in targets:
        z = min(skip[r])
        skip[r].remove(z)
        digit = next(p for p in range(b) if (m*p+r)//b == t and p not in perm.values())
        perm[z] = digit
    perm.update(zip(sorted(set(range(b))-set(perm)), sorted(set(range(b))-set(perm.values()))))
    out = [[[perm[i] for i in g] for g in row] for row in F]
    R = {(r,perm[z]) for r,z in reps}
    valid(b,out,R)
    return out,R


def valid(b,P,R):
    m=len(P)
    assert all(sorted(i for g in row for i in g)==list(range(b)) for row in P)
    assert len(R)==sum(map(len,P)) and all(len(row)<b for row in P)
    assert all(sum((r,d) in R for d in g)==1 for r,row in enumerate(P) for g in row)
    assert Counter((m*d+r)//b for r,d in R)=={r:len(row) for r,row in enumerate(P)}

def edges(b,F,single):
    m=len(F)
    inc=[[[],[]] for _ in F]
    for r in range(m):
        for d in range(b):
            v=(r,d)
            inc[(m*d+r)//b][int(v in single)].append(v)
    # Each block gets a path alternating single-in, double-out, ... , single-out.
    to=defaultdict(list)
    for r,groups in enumerate(F):
        D,S=inc[r]
        for g in groups:
            Y=sorted(((r,d) for d in g),key=lambda v:v in single)
            assert sum(y in single for y in Y)==1
            x=S.pop()
            for y in Y[:-1]:
                to[x].append(y)
                x=D.pop()
                to[x].append(y)
            to[x].append(Y[-1])
        assert not D and not S
    # Merge circuits by swapping lists of incoming scenes of equal multiplicity.
    def components():
        col={}
        for v in to:
            if v in col:continue
            stack=[v]
            while stack:
                x=stack.pop()
                if x in col:continue
                col[x]=v
                stack.extend(to[x])
        return col
    while True:
        col=components()
        if len(set(col.values()))==1:break
        representative={}
        for x in to:
            q=((m*x[1]+x[0])//b,len(to[x]))
            y=representative.setdefault(q,x)
            if col[x]!=col[y]:
                to[x],to[y]=to[y],to[x]
                break
        else:raise AssertionError("unmerged components")
        assert len(set(components().values()))<len(set(col.values()))
    return to

def make(b,F,single=None):
    m=len(F)
    assert all(sorted(sum(L,[]))==list(range(b)) for L in F)
    assert all(len(L)<b for L in F)
    valid(b,F,single)
    assert single is not None
    to=edges(b,F,single)
    stack,seq=[(0,0)],[]
    while stack:
        if to[stack[-1]]: stack.append(to[stack[-1]].pop())
        else:seq.append(stack.pop())
    seq.reverse()
    assert len(seq)==1+2*b*m-sum(map(len,F)) and seq[0]==seq[-1]
    assert all((r+m*d)//b==s for (r,d),(s,e) in zip(seq,seq[1:]))
    assert len(set(seq[:-1]))==m*b
    return [d for r,d in seq]




# From boijaaa/Epistemic-Exoskeleton, v0.15 visible.py
from collections import defaultdict
def certify(b,m,w,y,count_names=True):
    """Recover all constraints from the visible word and output only.
    Primary columns: one variable per block, plus one (digit, name) per occurrence.
    A candidate row chooses a name for one block. Count exact covers modulo renaming.
    """
    scenes=list(zip(w,y))
    assert all(0<=d<b for d in w+y)
    S=set(scenes)
    assert S==set(scenes[:-1]) and len(S)==b*m
    assert all(sum(d==p for d,_ in S)==m for p in range(b))
    parent={x:x for x in S}
    def find(x):
        while x!=parent[x]:
            x=parent[x]
        return x
    nxt={}
    for x,z in zip(scenes,scenes[1:]):
        parent[find(z)]=find(nxt.setdefault(x,z))
    blocks=defaultdict(set)
    for d,o in sorted(S):
        a=blocks[find((d,o))]
        assert d not in a
        a.add(d)
    groups=list(blocks.values())
    assert len(groups)==1+2*b*m-len(w)
    if not count_names: return sorted(tuple(sorted(g)) for g in groups)
    n=len(groups)
    anchor=0
    cover=[0]*(n+b*m)
    rows=[]
    for i,g in enumerate(groups):
        choices=range(m)
        if 0 in g:
            choices=[anchor];anchor+=1
        for c in choices:
            j=len(rows)
            bits=1<<i
            cover[i]|=1<<j
            for d in g:
                t=n+d*m+c;cover[t]|=1<<j;bits|=1<<t
            rows.append(bits)
    assert anchor==m
    def indices(bits):
        while bits:
            low=bits&-bits
            yield low.bit_length()-1
            bits-=low
    conflict=[]
    for a in rows:
        q=0
        for j in indices(a):q|=cover[j]
        conflict.append(q)
    def count(rem,available):
        if not rem:return 1
        best=m+1
        for i in indices(rem):
            p=available&cover[i];s=p.bit_count()
            if s<best:
                if not s:return 0
                best=s;options=p
                if s==1:break
        total=0
        for j in indices(options):
            total+=count(rem^rows[j],available&~conflict[j])
            if total>=2:break
        return total
    return count((1<<len(cover))-1,(1<<len(rows))-1)


def output(b,m,w):
    r=0
    y=[]
    for p in w:
        r,q=divmod(m*p+r,b)
        y.append(q)
    return y



from pathlib import Path
from itertools import chain
from math import prod
systems=Path('classes10.txt').read_text().strip().split('\n\n')
results=set()
print("input_msd,answer_msd")
for data in systems:
    P=[[[int(x) for x in g]for g in row.split()]for row in data.splitlines()]
    assert sorted(map(len,P))==[4,4,4,5,5,5,5,5,5,5]
    F,R=assign(10,P)
    w=make(10,F,R)
    y=output(10,10,w)
    assert certify(10,10,w,y,False)==sorted(tuple(sorted(g))for row in F for g in row)
    x="".join(str(a)for a in reversed(w))
    z="".join(str(a)for a in reversed(y))
    assert len(x)==154 and z==x[1:]+"0"
    results.add(x)
    print(x+","+z)
assert len(results)==len(systems)==454
