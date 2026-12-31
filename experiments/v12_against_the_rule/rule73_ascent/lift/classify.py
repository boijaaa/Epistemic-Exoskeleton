from itertools import product
from collections import defaultdict,Counter
P,Q='001000','211120'
def nexts(s,t):
 left=(t%2==1)
 out=''
 for i,w in enumerate(s):
  right=i+1<len(s) and s[i+1]=='0'
  out+=str(int(w)-1 if w!='0' else 1+int(left^right))
  left=w=='0'
 yield out
 if s[-1]=='0':yield out[:-1]+('2' if out[-1]=='1' else '1')
def classify(n):
 allwords=[''.join(a) for a in product('012',repeat=n)]
 graph=[{a:tuple(nexts(a,t)) for a in allwords} for t in [0,1]]
 reachable={b for row in graph[0].values() for b in row}
 def back(good,t,gap=''):
  return {s for s,ends in graph[t%2].items() if (not gap or s[0]=='0') and any((not gap or b[0]==gap) and b in good for b in ends)}
 out=defaultdict(set)
 for k in range(9):
  cur=set(allwords) if k==8 else back(allwords,0,'2')
  for _ in range(k):cur=back(back(cur,1),0,'1')
  for t in range(-1,-6,-1):cur=back(cur,t,'2' if t==-3 else '')
  for s in cur&reachable:out[s].add(k)
 print('width',n,'viable',len(out),'distribution',Counter(tuple(sorted(a)) for a in out.values()))
 d=defaultdict(set)
 for s,ks in out.items():
  p=P if s[0]=='0' else Q
  a=next(((i+1,c) for i,c in enumerate(s) if p[i%6]!=c),(0,'*'))
  d[p,a].update(ks)
 for a,vals in sorted(d.items()): print(a,vals)
 return out

def check():
 out=classify(9)
 assert len(out)==902 and all(len(k)==1 for k in out.values())
 assert {a for a,v in out.items() if v=={8}}=={'001000001','001000002','211120211','211120212'}
 # Verify trigger at relative -5 from first three characters with unrestricted exterior.
 for s in map(''.join,product('012',repeat=3)):
  condition=s in {'001','002','200','210','211','212'}
  for a in nexts(s,1):
   for b in nexts(a,0):
    assert (b[0]=='0' and b[1]!='0')==condition
 # Minimum positive-side black cells for each residue and each phase at actual t=0.
 best={}
 for a in map(''.join,product('01',repeat=10)):
  w=next(nexts(a,0))[:9]
  if w not in out:continue
  c=next(iter(out[w]))
  if c==8:continue
  key=(P if w[0]=='0' else Q,c)
  best[key]=min(best.get(key,(100,'')),(a.count('1'),a))
 for pair,v in sorted(best.items()):print('block,residue',pair,'minimum,mask',v)
 # The two marker blocks on the earlier layer.
 for p in [P,Q]:
  pre={a for a in map(''.join,product('012',repeat=6)) if p in set(nexts(a,0))}
  print('predecessors at -6',p,sorted(pre))
  assert pre==({'110111','112111'} if p==P else {'000001'})
 # Q + residual 2 iff the earlier six clocks all fire.
 for a in map(''.join,product('012',repeat=6)):
  for w in nexts(a,0):
   assert w.startswith('21111')==(a=='000000')
if __name__=='__main__':check()
