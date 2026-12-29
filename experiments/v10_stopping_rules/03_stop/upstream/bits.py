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
# Learn peer sensor from public examples on OTHER wiring families.
def calibrate(j,agent,n):
    pool=[k for k in range(4) if k!=agent]
    for t in range(n):
        h=8*(((j//96+1)%5)*12+t)+(3*t+2)%8
        x=(5*t+3)%16
        assert h//8!=j//8
        pool=[k for k in pool if R[h][16*k+x]==R[h][16*(1-agent)+x]]
    return pool
from functools import lru_cache
from math import comb
ALL=(1<<480)-1
Q=range(32)
M=[sum(r[q]<<j for j,r in enumerate(R)) for q in Q]
def members(s):
    while s:
        b=s&-s;yield b.bit_length()-1;s-=b
def keep(s,q,v):return s&(M[q] if v else ~M[q])
def balance(s,q):
    n=(s&M[q]).bit_count();return min(n,s.bit_count()-n)
@lru_cache(None)
def pred(s):return tuple(int((s&m).bit_count()*2>s.bit_count()) for m in M)
def errors(j,s):return [q for q in Q if pred(s)[q]!=R[j][q]]
def rep(s):return min(members(s),key=lambda h:len(errors(h,s)))
def choose(s,a,cap,used):
    return max((q for q in Q if q not in used and (cap[a] or q//16==a)),key=lambda q:(balance(s,q),q//16==a,-q))
def ans(j,q):return R[j][q]
def caps(j,m):return tuple(m=='learn' and len(calibrate(j,a,6))==1 for a in (0,1))
def start(j,c):
    s=ALL;qs=[]
    for a in [0,1]*3:
        q=choose(s,a,c,qs);qs.append(q);s=keep(s,q,ans(j,q))
    return rep(s),qs,s

@lru_cache(None)
def tree(s,c,rev,i=0,used=()):
    if i==10 or all(balance(s,q)==0 for q in Q):
        return {j:32-len(errors(j,s)) for j in members(s)}
    a=(([int(rev),1-int(rev)]*3)+[0,1]*2)[i]
    q=choose(s,a,c,used)
    out={}
    for v in (0,1):
        t=keep(s,q,v)
        if t:out.update(tree(t,c,rev,i+1,used+(q,)))
    return out
ids=range(480)
def transcript(j,c):
    s=ALL;used=[];x=0
    for i,a in enumerate([0,1]*3):
        q=choose(s,a,c,used);used.append(q)
        v=ans(j,q);s=keep(s,q,v);x|=v<<i
    return x
def run():
    with open('scores.csv','w',newline='') as f:
        w=csv.writer(f)
        w.writerow(['policy','reverse','bits','mask','correct','perfect','states']+list(ids))
        for mode,c in [('own',(False,False)),('both',(True,True))]:
            first=[transcript(j,c) for j in ids]
            for rev in [True,False]:
                for mask in range(64):
                    # Only retained answer bits select a group in the public dictionary.
                    groups=defaultdict(int)
                    for j,x in enumerate(first):groups[x&mask]|=1<<j
                    d={}
                    for s in groups.values():d.update(tree(s,c,rev))
                    scores=[d[j] for j in ids]
                    assert len(d)==480
                    w.writerow([mode,rev,mask.bit_count(),format(mask,'06b')[::-1],sum(scores),scores.count(32),len(groups)]+scores)
                tree.cache_clear()
if __name__=='__main__':run()

