"""Check primitive-word coverage and convert survivors to dwell cycles."""
from itertools import product
from collections import Counter
import csv,math
from pathlib import Path
from flag import candidates
if not __debug__:raise RuntimeError("Assertions required")
def records(filename):
    z=[line.split()for line in Path(filename).read_text().splitlines()]
    q={w:int(d)for w,d,p in z}
    assert len(z)==len(q)
    return q
def primitive(k):
    for t in product('1234567',repeat=k):
        s=''.join(t)
        if all(s<s[i:]+s[:i]for i in range(1,k)):yield s
def load(k):
    q=records(f'r{k}.txt')
    assert sorted(q)==list(primitive(k))
    return {w for w,d in q.items()if d<0}
def refine(u,name):
    q=records(name)
    assert set(q)==u
    return {w for w,d in q.items()if d<0}
def cycles(S,p):
    reps={}
    for w in S:
        k=len(w); assert k//math.gcd(k,3)==p
        for j in range(k):
            v=(w[j:]+w[:j])*3
            T=tuple(''.join(str(int(x)+(h==1))for h,x in enumerate(v[i:i+3])) for i in range(0,p*3,3))
            assert p==1 or T[0]!=T[1]
            reps[min(T,T[::-1])]=w
    return reps
u={k:load(k)for k in range(1,7)}
print("coarse",[(k,len(v))for k,v in u.items()])
C=u[1]|u[3];D=u[2]|u[6]
S=refine(C,'deeper.out')&refine(C,'focus.out')
P=refine(D,'deeper2.out')
with open('periods.csv','w',newline='')as f:
    o=csv.writer(f)
    o.writerow('min_T_period T_1 T_2 canonical_r min_y_period'.split())
    for j,F,N in [(1,S,27),(2,P,813)]:
        reps=cycles(F,j)
        assert len(reps)==N
        print('T period',j,'canonical r',len(F),'T candidates',len(reps))
        if j==1:print('constant candidates',sorted(S))
        for t,w in sorted(reps.items()):
            o.writerow([j,t[0],'' if j==1 else t[1],w,2*len(w)+3*sum(map(int,w))])
assert len(cycles(set(primitive(1))|set(primitive(3)),1))==343
assert len(cycles(set(primitive(2))|set(primitive(6)),2))==58653
assert not any('141' in w*4 for w in S|P)
V=records('base51.out')
assert list(V)==[w for k in range(4,10)for w in candidates(k)]
left={w for w,d in V.items()if d<0}
assert len(V)==33225 and len(left)==18 and not refine(left,'end51.out')
print('51 test',len(V),'second stage',len(left),'remaining 0')
