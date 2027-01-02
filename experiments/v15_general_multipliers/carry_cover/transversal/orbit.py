from itertools import permutations,product
def pts(g):return ''.join("0123456789AB"[i]for i in range(12)if g>>i&1)
PM=(3,132,264,528,1056,2112)
def norm(P):
 s,*rest=sorted(P,key=lambda x:(not x&1,x));return (s,*rest)
def apply(g,p):return sum(1<<p[i]for i in range(12)if g>>i&1)
G=[(a,b,*p,*(x+5 for x in p))for a,b in [(0,1),(1,0)]for p in permutations(range(2,7))]
def genrows():
 for i in range(7):
  for j in range(i+1,7):
   d=[1<<i|1<<j]+[1<<t for t in range(7)if t not in (i,j)]
   for c in product(range(6),repeat=5):
    if len(set(c)|{0})!=5:continue
    b=d.copy()
    for t,z in enumerate(c):b[z]|=1<<(t+7)
    r=norm(b)
    s=1
    while True:
      prev=s
      for g in PM+r:
        if s&g:s|=g
      if s==prev:break
    if s==4095:yield 'AB'[0 in c],r
def orbits():
 seen=set()
 indices={'A':0,'B':0}
 for t,r in sorted(genrows()):
  if r in seen:continue
  orbit={norm([apply(g,p)for g in r]) for p in G}
  assert r==min(orbit)
  seen.update(orbit)
  yield t,indices[t],len(orbit),r
  indices[t]+=len(orbit)
if __name__=='__main__':
 for t,i,n,r in orbits():print(t,i,n,' '.join(map(pts,r)))
