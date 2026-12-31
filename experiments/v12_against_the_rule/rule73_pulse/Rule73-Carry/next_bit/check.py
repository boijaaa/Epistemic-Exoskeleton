"""python3 check.py > edges.csv. Input from the center-prefix proof."""
from collections import defaultdict, Counter
from pathlib import Path
import csv, sys
if not __debug__: raise RuntimeError
W={}
for line in Path(__file__).with_name('center.txt').read_text().splitlines():
    t,k=map(int,line.split())
    w=tuple(k//3**i%3 for i in range(7,-1,-1))
    assert w not in W and w[0]==1-t%2
    W[w]=t
def fmt(w): return ''.join(map(str,w))
def nextrow(w):
    out=[1-w[0]]
    for i in range(1,7):
        x=w[i]
        out.append(x-1 if x else 1+int((w[i-1]==0)!=(w[i+1]==0)))
    return tuple(out)
edges=defaultdict(lambda:defaultdict(dict))
coarse=defaultdict(set)
for w,t in W.items():
    y=nextrow(w); x=w[:7]
    edges[x][y][w[7]]=t
    key=(x[0],)+tuple(int(z==0) for z in x[1:])
    coarse[key].add(y)
assert len(W)==1163 and len(edges)==499 and sum(map(len,edges.values()))==651
assert len(coarse)==128 and max(map(len,coarse.values()))==21
assert len(coarse[(0,)*7])==21
base=(1,)*7
tests=[base]+[base[:i]+(2,)+base[i+1:] for i in range(1,7)]
assert all(x+(1,) in W for x in tests)
assert all(x in edges for x in tests) and len({y for x in tests for y in edges[x]})==7
assert Counter((x[0],len(z)) for x,z in edges.items())=={(0,1):169,(1,1):178,(0,2):72,(1,2):80}
assert {fmt(x) for x,z in edges.items() if x[-1]==0 and len(z)==1}=={'0000220','1011220'}
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['current_0_to_6','next_0_to_6','need_bit','first_t_for_c7_0','first_t_for_c7_1','first_t_for_c7_2'])
for x,z in sorted(edges.items()):
    if len(z)>1:assert {frozenset(k==0 for k in b) for b in z.values()}=={frozenset([True]),frozenset([False])}
    for y,q in sorted(z.items()):out.writerow([fmt(x),fmt(y),int(len(z)>1)]+[q.get(i,'') for i in range(3)])
assert min((max(min(q.values()) for q in z.values()),fmt(x)) for x,z in edges.items() if len(z)>1)==(68,'1000100')
