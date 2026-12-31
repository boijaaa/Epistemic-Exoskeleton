"""Python 3.10+. Deterministic finite pilot, no dependencies."""
from itertools import combinations,product
from collections import Counter,defaultdict
import csv
def gates(j,x,k):
    a,b=list(combinations(range(4),2))[j//80]
    c,d=list(combinations(range(5),2))[j//8%10]
    def op(u,v,m): return (u|v) if j&m else (u&v)
    p=op(x[a],x[b],4)^(k==1)
    z=x+(p,)
    q=op(z[c],z[d],2)^(k==2)
    return op(p,q,1)
def row(j):
    y,a,b=zip(*[[gates(j,x,k) for k in range(3)] for x in product(range(2),repeat=4)])
    f=tuple(i^u for i,u in zip(y,a))
    g=tuple(i^u for i,u in zip(y,b))
    return y+tuple(i|u for i,u in zip(f,g))+f+g
R=list(map(row,range(480)))
assert [len(set(r[a:b] for r in R)) for a,b in [(0,16),(16,32),(0,32)]]==[68,109,264]
assert len(set(r[:16]+r[32:] for r in R))==408

