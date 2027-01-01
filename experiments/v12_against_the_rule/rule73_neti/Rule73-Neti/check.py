"""Independent local-rule check, plus replay from supplied Rule 73 strips."""
import csv
from itertools import product
from proof import F,advance,L
def tick(s):
    return ''.join(str(1+((a=='0')^(c=='0'))) if b=='0' else str(int(b)-1)for a,b,c in zip(s,s[1:],s[2:]))
for w in product('012',repeat=5):
 assert tick(tick(w))==F(*w[1:4])
R={int(r['time']):r['half_row']for r in csv.DictReader(open('strips.csv'))}
def clocks(t):
 return ''.join('0'if a=='0'else '1' if b=='0'else '2' for a,b in zip(R[t][::2],R[t+1][::2]))
def r(t):
 w=R[t]
 return next(i for i,q in enumerate(w)if q!=w[0])
for t,u in R.items():
 if t+1 not in R:continue
 assert ''.join('1' if (u[1]+u)[i:i+3] in ('000','011','110')else '0' for i in range(len(u)-1))==R[t+1][:-1]
 if t%2:
  assert r(t)==2*L(clocks(t))
  if t+3 in R:assert advance(clocks(t))==clocks(t+2)[:-1]
for t0,stop,want in [(467385,467455,[7,11,15,19,27,7]),(1872207,1872271,[7,11,15,19,23,11])]:
 collisions=[(t,2*r(t)-1)for t in range(t0,stop+1)if r(t-1)==1]
 assert [v for t,v in collisions if v>3]==want
 print(collisions)
print('All checks passed.')
