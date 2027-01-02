# Adapted from boijaaa/Epistemic-Exoskeleton, v0.15 lift.py
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError("Run without -O for verification.")
SEEDFILE=Path(__file__).with_name("seed_many.json")
SEEDS=json.loads(SEEDFILE.read_text()) if SEEDFILE.exists() else {}
from strips import family, groups, cut
from collections import Counter,defaultdict

def bound(b,m):
    if m==1:return b
    if m%2:return m*bound(b,m-1)//(m-1)
    h=m//2
    i=(h-1).bit_length()
    return m-1+2**i+(b-1-i)*h

def relation(b,m):
    return 1+2*b*m-bound(b,m)

def relabel(F,D):
    return [[[D[i] for i in g] for g in row] for row in F]

def valid(b,P,R):
    m=len(P)
    assert all(sorted(i for g in row for i in g)==list(range(b)) for row in P)
    assert len(R)==sum(map(len,P)) and all(len(row)<b for row in P)
    assert all(sum((r,d) in R for d in g)==1 for r,row in enumerate(P) for g in row)
    assert Counter((m*d+r)//b for r,d in R)=={r:len(row) for r,row in enumerate(P)}

def crossing(g,m):
    return len(g)==2 and 0 not in g and min(g)<=cut(m)<max(g)

def initial(b,m):
    # Assign one representative per block, saturating the target capacities.
    from random import Random
    rng=Random(1000*b+m)
    P=family(b,m)
    assert sum(map(len,P))==groups(b,m)
    key=f"{b},{m}"
    for t in range(1 if key in SEEDS else 500):
        D=SEEDS.get(key) or list(range(b))
        if t:rng.shuffle(D)
        assert sorted(D)==list(range(b))
        out={}
        for r,row in enumerate(P):
            for j,g in enumerate(row):
                cand=[min(g)] if b>=2*cut(m)+1 and crossing(g,m) else g
                out[r,j]={(m*D[i]+r)//b:i for i in cand}
        slots=[[] for _ in range(m)]
        def dfs(x,seen):
            for q in out[x]:
                if q in seen:continue
                if len(slots[q])<len(P[q]):
                    slots[q].append(x);return True
            for q in out[x]:
                if q in seen:continue
                seen.add(q)
                for i,z in enumerate(slots[q]):
                    if dfs(z,seen):
                        slots[q][i]=x;return True
            return False
        if all(dfs(x,set()) for x in sorted(out,key=lambda x:len(out[x]))):
            R={(x[0],out[x][q]) for q,L in enumerate(slots) for x in L}
            valid(b,relabel(P,D),{(r,D[i]) for r,i in R})
            return D,R
    raise ValueError((b,m))

def lift(b,m,D,R):
    def move(i):return i if i<=cut(m) else i+2*m
    E=[None]*(b+2*m)
    for i,p in enumerate(D):E[move(i)]=p+2*((m*p+m-1)//b)
    for t in range(m):
        for j in (0,1):E[cut(m)+1+2*t+j]=(t+1)*b//m+2*t+j
    S={(r,move(i)) for r,i in R}
    for r,row in enumerate(family(b+2*m,m)):
        counts=Counter()
        for g in row:
            if not any((r,i) in S for i in g):
                assert cut(m)<min(g)<=cut(m)+2*m
                S.add((r,min(g)))
                counts[(min(g)-cut(m)-1)//2]+=1
            if crossing(g,m):assert (r,min(g)) in S
        assert counts=={t:1 for t in range(m)}
    return E,S

def generate(b,m):
    assert m>=9 and b>m
    c=2*cut(m)+1
    base=b if b<c else (b-c)%(2*m)+c
    D,R=initial(base,m)
    for old in range(base,b,2*m):D,R=lift(old,m,D,R)
    P=relabel(family(b,m),D)
    C={(r,D[i]) for r,i in R}
    valid(b,P,C)
    return P,C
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
    assert sum(map(len,F))<=bound(b,m)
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


