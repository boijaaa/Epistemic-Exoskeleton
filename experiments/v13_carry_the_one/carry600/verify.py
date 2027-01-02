from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool, CNF
from collections import Counter
X,Y,Z=open('decimal.txt').read().split()
assert len(X)==len(Y)==len(Z)==600 and int(X)+int(Y)==int(Z)
P=IDPool()
v=lambda *x:P.id(x)
F=CNF()
F.append([-v('s',0)])
different=[]
for x in range(10):
 for y in range(10):
  for c in range(2):
   t=x+y+c
   out=[v('o',x,y,c,d) for d in range(10)]
   F.extend(CardEnc.equals(out,1,vpool=P).clauses)
   different.extend([-out[t%10],(-1 if t>=10 else 1)*v('t',x,y,c)])
F.append(different)
errors=[]
rows=Counter()
carry=0
for i,(x,y,z) in enumerate(zip(*[map(int,a[::-1]) for a in (X,Y,Z)])):
 rows[x,y,carry]+=1
 carry=(x+y+carry)//10
 errors.append(v('err',i))
 for c in range(2):
  g=(-1 if c else 1)*v('s',i)
  t=v('t',x,y,c)
  s=v('s',i+1)
  F.append([g,-t,s]);F.append([g,t,-s])
  F.append([g,v('o',x,y,c,z),errors[-1]])
assert len(rows)==200 and set(rows.values())=={3}
for d in [2,3]:
 G=F.copy()
 G.extend(CardEnc.atmost(errors,d,vpool=P).clauses)
 G.to_file('d%d.cnf'%d)
 with Solver(name='cadical195',bootstrap_with=G) as solver:
  sat=solver.solve()
  print(d,G.nv,len(G.clauses),sat,flush=True)
  assert sat==(d==3)
