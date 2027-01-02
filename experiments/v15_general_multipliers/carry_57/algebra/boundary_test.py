"""Four rows showing the boundary obstruction despite rigid triples and pair inequalities."""
from itertools import combinations, product
from collections import Counter
from rank import boundary_rank

rows=[
'012 3 46 59 7B 8A',
'013 26A 47 58 9 B',
'014 289 35 6B 7 A',
'0234 1 57 69 8 AB',
]
V=(1<<12)-1
W=V^3
P=[[sum(1<<int(c,12) for c in word) for word in line.split()] for line in rows]
for row in P:assert len(row)==6 and sum(row)==V and sum(x.bit_count() for x in row)==12
def count(g,covered):
    if not g: return int(all(x==V for x in covered))
    x=g[0]
    n=0
    for i,m in enumerate(covered):
        if x&m: continue
        covered[i]^=x
        n+=count(g[1:],covered)
        covered[i]^=x
    return n
def rigidity(s):
    g=sorted([x for i in s for x in P[i] if not x&1],key=int.bit_count,reverse=True)
    a=[next(x for x in P[i] if x&1) for i in s]
    return count(g,a)
for n in (2,3,4):
    t=[rigidity(b) for b in combinations(range(4),n)]
    print(n,'rows: normalized counts',t)
    assert all(a==1 if n<4 else a>1 for a in t)

sat=[]
for w in range(1,V):
    k=w.bit_count()
    d=sorted([sum(x&w==x for x in row) for row in P],reverse=True)
    assert d[0]+d[1]<=k
    assert k%2 or d.count(k//2)<4
    if sum(d)==2*k-1:sat.append(w)
print('Subsets at equality',len(sat))
assert W in sat
print('First boundary',boundary_rank(P,W))
assert not boundary_rank(P,W)[-1]
cross=[x for row in P for x in row if x&W and x&~W]
I=sorted([x for row in P for x in row if x&W==x],key=int.bit_count,reverse=True)
assert len(I)==19
def fmt(x):return ''.join('0123456789AB'[i] for i in range(12) if (x>>i)&1)
print('Crossing blocks:',[fmt(g) for g in cross])
print('Edges:',[(fmt(a),fmt(b))for a,b in combinations(cross,2) if a&b&W])
def parity(colors):
    covered=[V^W]*4
    for g,c in zip(cross,colors):
        if covered[c]&g&W:return 0
        covered[c]|=g&W
    return count(I,covered)%2
c=Counter(parity(colors) for colors in product(range(4),repeat=len(cross)))
print('Parity for crossing label assignments',sorted(c.items()))
assert set(c)=={0}

# Sharp example. Boundary graph path 012 -- 023 -- 013 with 014 isolated.
rows=[
'012 3B 4 59 68 7A',
'013 256 49 7 8A B',
'014 2A 3 5 6 789B',
'023 1 457 6AB 8 9',
]
P=[[sum(1<<int(c,12) for c in word) for word in line.split()] for line in rows]
for row in P:assert len(row)==6 and sum(row)==V and sum(x.bit_count() for x in row)==12
assert rigidity(range(4))==1
print('Second boundary',boundary_rank(P,W))
assert all(boundary_rank(P,w)[-1] for w in range(1,V))
print('Second example: unique, with rank 2')
cross=[x for row in P for x in row if x&W and x&~W]
I=sorted([x for row in P for x in row if x&W==x],key=int.bit_count,reverse=True)
assert len(I)==19
print('Crossing blocks:',[fmt(g) for g in cross])
print('Edges:',[(fmt(a),fmt(b))for a,b in combinations(cross,2) if a&b&W])
def exact(colors):
    covered=[V^W]*4
    for g,c in zip(cross,colors):
        if covered[c]&g&W:return 0
        covered[c]|=g&W
    return count(I,covered)
full=Counter()
for colors in product(range(4),repeat=len(cross)):
    n=exact(colors)
    assert n%2==int(len({colors[0],colors[1],colors[3]})==3)
    full[n]+=1
print('Counts of extensions with frequencies',sorted(full.items()))
print('Odd total',sum(f for n,f in full.items() if n%2))
