"""Finite proofs for every k>=1. Only Python 3.9+ standard library, assertions on."""
from functools import lru_cache
from itertools import product, combinations
if not __debug__: raise RuntimeError("Enable assertions")
W='000220220000'
# Target words at T-1,T-2,T-3, respectively.
PAST=('111001001111','220110110220','001021201001')

def step(l,m,r):
    return m-1 if m else 1+((l==0)^(r==0))

def cycle(w):
    v=list(map(int,w))
    return ''.join(str(step(v[i-1],x,v[(i+1)%len(v)])) for i,x in enumerate(v))

w=W
for j in range(10):
    print('periodic',j,w)
    if j==7 or j==9: assert w=='01'*6
    w=cycle(w)

# T odd. A vertical trace from T-8 through T obeys each single clock's
# countdown. Check its reset using both neighbors when extending rightward.
V=[(i,) for i in range(3)]
for _ in range(8):
    V=[u+(x,) for u in V for x in ((u[-1]-1,) if u[-1] else (1,2))]
origin=tuple(i%2 for i in range(9))
@lru_cache(None)
def right(a,b):
    return tuple(c for c in V if all(step(a[i],b[i],c[i])==b[i+1] for i in range(8)))

def read(P,word,off=0):
    # Include a flag for paths failing to reproduce any of the 3 earlier words.
    for j,x in enumerate(word):
        Q=set()
        for a,b,err in P:
            if b[-1]!=int(x):continue
            wrong=err or any(b[-2-d]!=int(p[(j+off)%12]) for d,p in enumerate(PAST))
            for c in right(a,b):Q.add((b,c,wrong))
        P=Q
    return P

def check(Q):
    assert Q and not any(e for a,b,e in Q)
    return len(Q)

def gate(Q):
    # Clocks 12k+4,...,12k+9, followed by their right neighbor.
    # Enumerate histories, merging equal last pairs and equal readings.
    live={(a,b,'','','') for a,b,e in Q}
    for i in range(6):
        live={(b,c,s+str(b[-1]),v+str(b[-3]),u+str(b[-4]))
              for a,b,s,v,u in live for c in right(a,b)}
    good=set();bad=set(); cases=set()
    for a,b,s,v,u in live:
        if not right(a,b):continue
        hit=(s=='220220')
        assert hit==(v=='110110' and b[-3]!=0)
        if v=='110110':
            assert s==('220221' if b[-3]==0 else '220220')
            cases.add((b[-3],s))
        seen=u+str(b[-4])
        (good if hit else bad).add(seen)
    assert cases=={(0,'220221'),(1,'220220'),(2,'220220')}
    assert good=={'0212010'}
    assert not good&bad
    masks=[]
    for l in range(1,8):
        for I in combinations(range(7),l):
            if all(any(x[i]!='0212010'[i] for i in I) for x in bad):
                masks.append(''.join(str(i+1) for i in I))
        if masks:break
    assert masks==['23567','24567']
    print('gate',sorted(cases),'T-3 negative readings',len(bad),'shortest masks',masks)

print('vertical traces',len(V))
P={(origin,b,False) for b in V}
seen={}
for k in range(1,12):
    P=read(P,W)
    Q=read(P,'000')
    R=read(Q,'220220',3)
    print('prefix',k,check(P),check(Q),check(R))
    key=frozenset(P)
    if key in seen:
        print('same complete set after',seen[key],'and',k,'copies')
        break
    seen[key]=k
    gate(Q)
else:raise AssertionError('no induction closure')

# Early times and the odd-time hypothesis.
v=[1]+[0]*30
for t in range(8):
    if t%2:assert v[1:13]!=list(map(int,W))
    v=[1-v[0]]+[step(v[i-1],v[i],v[i+1]) for i in range(1,len(v)-1)]

# W^k, or its prefix of length 12k+3 or 12k+9, is equivalent to
# corresponding T-2 word with a nonfiring extra neighbor. Sufficiency:
# the three endpoints are all 0 in T-2 word; left neighbor internal at endpoint
# is nonzero. Test the edge and a full period for each cut.
for j in (0,3,9):
    for guard in (0,1,2):
        v=[0]+list(map(int,(PAST[1]*3)[:24+j]))+[guard,1]
        for h in range(2):
            v=[1-v[0]]+[step(v[i-1],v[i],v[i+1]) for i in range(1,len(v)-1)]
        assert (v[1:]==list(map(int,(W*3)[:24+j])))==(guard!=0)
# Local counterfactual on the receiver. Keep T-2 input, toggle only the
# incoming firing at T-1. Replace the left neighbor's nonfire by a fire.
for left in (0,1,2):
    a=[left]+list(map(int,'001001'))+[0]
    s=''.join(str(step(a[i-1],a[i],a[i+1])) for i in range(1,7))
    assert s==('120220' if left==0 else '220220')
    print('sender last wait at T-1',left,'receiver at T',s)
print('OK')

# No boundary assumption. A label consists of BOTH preceding words (-3,-2).
labels=[('001021201001','220110110220'),('100220000100','022112112022'),
        ('010000220010','202112112202'),('010000221001','202112110220'),
        ('001220000100','220112112022')]
def block(P):
    live={(a,b,'','') for a,b in P}
    for x in W:
        live={(b,c,u+str(b[-4]),v+str(b[-3]))
              for a,b,u,v in live if b[-1]==int(x) for c in right(a,b)}
    out={}
    for a,b,u,v in live:
        lab=chr(65+labels.index((u,v)))
        out.setdefault(lab,set()).add((a,b))
    return out
start=block(set(product(V,V)))
assert set(start)==set("ABCDE")
for name,P in sorted(start.items()):
    outs=block(P)
    assert set(outs)==set(dict(A="A",B="B",C="CD",D="",E="B")[name])
    for lab,val in outs.items():assert val==start[lab]
    print('anywhere',name,len(P),'to',''.join(sorted(outs)) or 'stop')
for a,b in labels[:3]:
    assert cycle(a)==b and cycle(b)==PAST[0] and cycle(PAST[0])==W
print('all certificates OK')
