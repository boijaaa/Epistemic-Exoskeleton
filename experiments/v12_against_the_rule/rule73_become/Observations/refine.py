"""A rule-73 observer with a binary tree of progressively refined comparisons."""
from math import isqrt
from collections import defaultdict,Counter
import csv
def color(a,b,c):
    return int(a+b+c in ('000','011','110'))
def table(u,n):
    for i in range(max(n-1,1),len(u)-1):
        yield (u[i-n+1:i+1], color(*u[i-1:i+2]),i)
def split(u):
    # The answers refine the observer only on training rows. If a question
    # is unresolved, ask for one more cell on the left. No right neighbor.
    for i in range(limit-1,len(u)-1):
        y=color(*u[i-1:i+2])
        for k in range(1,limit+1):
            learned[u[i-k+1:i+1]][y]+=1
def evaluate(u):
    # back off for unseen contexts. Deterministic tie label 0.
    wrong=total=asked=0
    for i in range(limit-1,len(u)-1):
        y=color(*u[i-1:i+2])
        for k in range(1,limit+1):
            v=learned.get(u[i-k+1:i+1])
            if not v:break
            pred=int(v[1]>v[0]); depth=k
            if min(v)==0:break
        wrong+=pred!=y; total+=1;asked+=depth
    return wrong,total,asked
def analyze(t,u):
    # Same parity; no coordinate ID. Matching length n includes the target site.
    z=isqrt(t);n=1;witness=None
    while True:
        seen={};pair=None
        for word,y,i in table(u,n):
            key=(word,i%2)
            if key in seen and seen[key][0]!=y:
                pair=(n,word,seen[key][1]+z,i+z,seen[key][0],y);break
            seen[key]=(y,i)
        if not pair:break
        witness=pair;n+=1
    print(t,z,*witness)
    wr.writerow([t,z,*witness])
limit=20;learned=defaultdict(lambda:[0,0]);test=[]
with open('windows.csv','w',newline='') as out:
    wr=csv.writer(out,lineterminator='\n'); wr.writerow('time start width matching_word x1 x2 next1 next2'.split())
    for line in open('rows.txt'):
        t,u=line.split();t=int(t)
        assert len(u)==isqrt(t)+1
        analyze(t,u)
        if t<65536:split(u)
        else:test.append((t,u))
print('splitting nodes by width',sorted(Counter(len(w) for w,c in learned.items() if min(c)>0 and len(w)<limit).items()))
for t,u in test:print('test',t,'mistakes,total,depth_sum',*evaluate(u))
