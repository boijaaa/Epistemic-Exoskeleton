"""Pair rows, choose one representative per group, then read an Euler tour.
Only the last optional certification tests unique naming. Run without -O.
The edges and make routines come from the v0.15 lift.py in Epistemic-Exoskeleton.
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
    assert 4 <= m < b and b % 2 == m % 2 == 0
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



def example(b,P,certify=False):
    from visible import output,certify as recount
    m=len(P)
    F,R=assign(b,P)
    w=make(b,F,R)
    y=output(b,m,w)
    assert recount(b,m,w,y,False)==sorted(tuple(sorted(g)) for row in F for g in row)
    if certify:
        assert recount(b,m,w,y)==1
    return w,y

if __name__ == "__main__":
    from strips import family
    if len(sys.argv)>1:
        with open(sys.argv[1]) as source:
            P=json.load(source)
        b=sum(map(len,P[0]))
        w,y=example(b,P,True)
        print(json.dumps(dict(base=b,m=len(P),length=len(w),input_lsd=w,answer_lsd=y)))
    else:
        for b in range(12,102,2):
            P=family(b,10)
            w,y=example(b,P,b==12)
            assert len(w)==15*b+5
            if b==12:
                for t in [w,y]:
                    print(''.join('0123456789AB'[v] for v in reversed(t)))
        print("PASS 45 even bases, construction and reconstructed groups.")
        print("Unique naming recounted for the 185-digit example in base 12.")
