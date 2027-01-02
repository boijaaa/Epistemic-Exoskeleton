"""Check all three-matching classes independently, then audit the search log."""
from pathlib import Path
import itertools,re
root=Path(__file__).parent
def matchings(v):
    if not v:
        yield ()
        return
    for i in range(1,len(v)):
        for tail in matchings(v[1:i]+v[i+1:]):
            yield ((v[0],v[i]),)+tail
def invol(row):
    r=[0]*12
    for i,j in row:
        r[i]=j
        r[j]=i
    return tuple(r)
A=invol([(i,(i+1)%12) for i in range(1,12,2)])
B=invol([(i,i+1) for i in range(0,12,2)])
def cycle(a,b,x):
    result=[]
    for step in range(12):
        result.append(x)
        x=(a if step%2 else b)[x]
    return result
def unique(p):
    # Exactly one extension of the prescribed three colors at vertex 0.
    used=[0]*12
    for c,r in enumerate(p):
        used[r[0]] |= 1<<c
    edges=[(u,r[u]) for u in range(1,12) for r in p if u<r[u]]
    def count(i):
        if i==len(edges):return 1
        u,v=edges[i]
        n=0
        for c in (1,2,4):
            if (used[u]|used[v])&c:continue
            used[u]|=c
            used[v]|=c
            n+=count(i+1)
            used[u]^=c
            used[v]^=c
            if n>=2:break
        return n
    return count(0)==1
def encode(cyc,c):
    digits="0123456789AB"
    x=[cyc.index(c[u]) for u in cyc]
    return ''.join(digits[i]+digits[j] for i,j in enumerate(x) if i<j)
def representative(p):
    return min(encode(cycle(a,b,u),c) for a,b,c in itertools.permutations(p) for u in range(12))
classes=set()
for row in matchings(tuple(range(12))):
    c=invol(row)
    if all(len(set(cycle(x,c,0)))==12 for x in (A,B)) and unique((A,B,c)):
        classes.add(representative((A,B,c)))
source=re.findall(r'"([0-9AB]{12})"',(root/'threeM.cpp').read_text())
source.remove('0123456789AB')
def read_matching(w):
    return invol([(int(w[j],12),int(w[j+1],12)) for j in range(0,12,2)])
assert len(source)==7 and classes=={representative((A,B,read_matching(w))) for w in source}
print('PASS. Three matching classes',len(source))
log=(root/'threeM.log').read_text().splitlines()
t=[(int(f[1]),int(f[3])) for line in log if (f:=line.split())[0]=='type']
assert t==list(enumerate([19246,18585,9503,15234,11950,16014,4632]))
expected=[]
for i,w in enumerate(source):
    r=invol([(int(w[j],12),int(w[j+1],12)) for j in range(0,12,2)])
    for mask in range(4096):
        if bin(mask).count('1')==7 and all(mask&((1<<k)|(1<<a[k])) for k in range(12) for a in (A,B,r)):
            expected.append((i,mask))
actual=[]
for line in log:
    f=line.split()
    if f[0]=='type': i=int(f[1])
    if f[0]=='test': actual.append((i,int(f[1])))
assert actual==expected
assert log[-1].startswith('DONE 21 3673482 95 0 time ')
print('PASS. Transversal cases, five-row tests, six-row tests, unique six',*log[-1].split()[1:5])
