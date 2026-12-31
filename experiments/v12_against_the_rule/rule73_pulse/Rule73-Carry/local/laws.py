"""Rule 73. Reproduce the 9-clock vocabulary and the local-law calculation."""
from collections import defaultdict
from heapq import heappop, heappush
if not __debug__: raise RuntimeError("Use Python without -O")
def F(a):
    return tuple(x-1 if x else 1+int((a[i-1]==0)!=(a[i+1]==0)) for i,x in enumerate(a[1:-1],1))

def vocab():
    # The edge of the affected interval moves by at most one clock per tick.
    # Keep the full affected interval and padding on both sides.
    S=set()
    a=(0,)*10+(1,)+(0,)*10
    for t in range(4074):
        before=len(S)
        S.update(a[i:i+9] for i in range(len(a)-8))
        if t==4073: assert before<len(S)==5470
        a=F((t%2,t%2)+a+(t%2,t%2))
    def extend(W):
        tails=defaultdict(list)
        for w in W:tails[w[:-1]].append(w[-1:])
        return {w+y for w in W for y in tails.get(w[1:],[])}
    assert set(map(F,extend(extend(S))))<=S
    print('9-clock words through step 4073',len(S),'closed')
    return S
def data(S,n,p):
 D=sorted(set(x[1:-1] for x in S))
 assert set(F(x) for x in S)<=set(D)
 G=sorted(set(x[:-1] for x in S)|set(x[1:] for x in S))
 tree=[]
 q={x[:-1]:x[:-1] for x in D}
 def root(x):
  while x!=q[x]:x=q[x]
  return x
 for x in D:
  a,b=root(x[:-1]),root(x[1:])
  if a!=b:tree.append(x);q[a]=b
 assert len(q)==len(tree)+1
 V={}
 def put(name):
  key=len(V);V[name]=key
 for t in range(p):
  for x in D:
   if any(x) and x not in tree:put(('D',t,x))
  for x in G:
   if any(x):put(('G',t,x))
  put(('S',t))
 rows=[]
 for t in range(p):
  for x in sorted(S):
   r=defaultdict(int)
   for k,z in [(('D',t,x[1:-1]),1),(('D',(t+1)%p,F(x)),-1),(('G',t,x[1:]),1),(('G',t,x[:-1]),-1),(('S',t),-1)]:
    if k in V:r[V[k]]+=z
   rows.append({k:v for k,v in r.items() if v})
 return V,rows
def reduce(V,rows):

 B=[set() for _ in V];Q=[]
 def add(i):
  r=rows[i]
  if any(abs(v)==1 for v in r.values()):heappush(Q,(len(r),i))
  for j in r:B[j].add(i)
 for i in range(len(rows)):add(i)
 rank=0
 while Q:
  l,i=heappop(Q)
  a=rows[i]
  if l!=len(a):continue
  sel=[j for j,v in a.items() if abs(v)==1]
  if not sel:continue
  j=min(sel,key=lambda k:(len(B[k]),k))
  for h in a:B[h].remove(i)
  rows[i]={};rank+=1
  for t in sorted(B[j]):
   b=rows[t]
   c=b[j]*a[j]
   for h,z in a.items():
    b[h]=b.get(h,0)-c*z
    if not b[h]:
     del b[h];B[h].discard(t)
    else:B[h].add(t)
   if any(abs(v)==1 for v in b.values()):heappush(Q,(len(b),t))
 remain=[r for r in rows if r]
 return (len(V),rank,len(remain),len(V)-rank,set(tuple(sorted(r.items())) for r in remain))
def check():
    S=vocab()
    # One-step coefficient block from t=0 to t=1, with later density only.
    v,r=data(S,7,2)
    m=len(v)//2
    d=sum(key[0]=='D' for key in v)//2
    assert d==561 and m==2855
    rows=[{j+k*m:a for j,a in row.items()} for k in range(9) for row in r[:len(S)]]
    size,rank,left,free,remain=reduce(range(9*m+d),rows)
    print('equations',len(rows),'columns',size,'unit pivots',rank,'remaining columns',free)
    assert free==2
    inds=sorted({j for row in remain for j,z in row})
    assert len(inds)==2
    vectors={tuple(dict(row).get(j,0) for j in inds) for row in remain}
    assert all(x%2==y%2==0 for x,y in vectors)
    print('residual columns',inds)
    a,b=next((a,b) for a in sorted(vectors) for b in sorted(vectors) if abs(a[0]*b[1]-a[1]*b[0])==4)
    print('two residual equations of determinant +/-4',a,b)
    # Two independent group-valued normal forms, using 2-torsion coefficients.
    for x in S:
        y=F(x);u=x[1]
        l=int(x[0]==x[1]==0);r=int(x[1]==x[2]==0)
        assert (u-y[0]+r-l-1)%2==0
        assert (int(y[0]==2)+r-l)%2==0
    assert (1,)*9 in S
    assert all(tuple(1 if i!=j else 2 for i in range(9)) in S for j in range(9))
    print('OK')
if __name__=='__main__':check()
