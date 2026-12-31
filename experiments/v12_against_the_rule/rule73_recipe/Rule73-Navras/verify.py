"""Check concrete witnesses, both scans, and small counting lemmas."""
from collections import Counter
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,"prior")
from threshold import cost
assert __debug__
W="000220220000"
labels=dict(A="001021201001",B="100220000100",C="010000220010",D="010000221001",E="001220000100")
rows=[(int(t),int(i),int(m),h) for t,i,m,h in (s.split() for s in Path("space.txt").read_text().splitlines())]
assert rows==sorted(rows) and len({(t,i) for t,i,m,h in rows})==len(rows)
for t,i,m,h in rows:
    assert 24<=m<72 and len(h)==m//12
    assert all(y in dict(A="A",B="B",C="CD",D="",E="B")[x] for x,y in zip(h,h[1:]))
print("spatial",len(rows),sorted(Counter(h for t,i,m,h in rows).items()))
triples=[r for r in rows if r[2]>=36]
assert len(triples)==2
for name,(T,I,M,H) in zip(("raw.txt","raw2.txt"),triples):
    lines=Path(name).read_text().splitlines()
    assert lines[0]==f"T {T} I {I}" and f"match {M}" in lines
    tr={int(s[0]):''.join(s[1:]) for s in map(str.split,lines) if s[0].lstrip('-').isdigit()}
    assert tr[-3][10:46]==''.join(labels[x] for x in H)
    assert tr[0][10:10+M]==(W*6)[:M] and tr[0][10+M]!=W[M%12]
    for t in range(-25,10):
        p=list(map(int,tr[t]))
        assert tr[t+1][1:-1]==''.join(str(b-1 if b else 1+((a==0)^(c==0))) for a,b,c in zip(p,p[1:],p[2:]))
    tag=f"black at x={2*I+35} offsets "
    assert lines[-1].startswith(tag)
    hits=list(map(int,lines[-1][len(tag):].split()))
    assert 5 in hits and all(u<=5 or u>=53 for u in hits)
    print(T,I,M,H,"middle black",hits[:4])
# Offsets in 12q+r. Checking periods 1..4 suffices because increasing q by 1
# adds 12 to H and 36 to g. Test all choices of the first mismatch.
for m in range(12,60):
    for z in map(''.join,product('012',repeat=3)):
        if z[0]==W[m%12]:continue
        h=m-cost(5,m%12,z)
        q,r=divmod(h-1,6)
        g=18*q+[5,9,11,15,17,19][r]
        for k in range(1,6):
            assert (m>=12*k)==(g>=36*k-7)
            assert (m>=12*k+3)==(g>=36*k+1)
            assert (m>=12*k+8)==(g>=36*k+19)
            assert (m>=12*k+12)==(g>=36*k+29)
print("gap thresholds OK")
# Last nonempty mirrored preimages, forward verification of witnesses.
for line in Path("rings.txt").read_text().splitlines():
    if not line.startswith("first"):continue
    d=int(line.split()[3].rstrip(','))
    a=line.split()[-1]
    v=list(map(int,a+a[-2:0:-1]))
    for _ in range(d-1):
        v=[b-1 if b else 1+((v[i-1]==0)^(v[(i+1)%len(v)]==0)) for i,b in enumerate(v)]
    assert ''.join(map(str,v[1:]+v[:1]))==W*(len(v)//12)
    print("period",len(v),"witness depth",d-1)
