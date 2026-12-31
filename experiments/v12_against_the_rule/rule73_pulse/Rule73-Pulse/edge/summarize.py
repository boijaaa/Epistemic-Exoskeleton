from pathlib import Path
rows=[list(map(int,line.split())) for line in Path('gate2.txt').read_text().splitlines()[1:]]
for j in range(4):
 for n in range(2):
  for C in range(2):
   offsets=[(7*d+3+q,d,q,z) for q,k,c,*hits in rows if c==C and k==j for d,z in enumerate(hits) if z and not((n+d+q)%2)]
   print(j,n,C,sorted(offsets)[:4])
a=[1]+[0]*151;C=0
for t in range(122):
 if t%2:
  s=''.join(map(str,a[1:]))
  if s[:6] in ['001000','211120','211121']:print(t,s[:13],C)
  C^=a[1]==0
 a=[x-1 if x else 1+((a[abs(i-1)]==0)^(a[(i+1)%len(a)]==0)) for i,x in enumerate(a)]
from itertools import product
for word in ["2111200","211121"]:
 for suffix in product(range(3),repeat=9-len(word)):
  a=[0]+list(map(int,word))+list(suffix)
  f=[]
  for t in range(16):
   f.append(a[1]==0)
   a=[x-1 if x else 1+((a[abs(i-1)]==0)^(a[(i+1)%len(a)]==0)) for i,x in enumerate(a)]
  assert all(f[i] for i in [2,5,7,9,11,13]) and not f[15]
print("suffix check exhausted")
table=[5,3,1,10,9,8,5,12,4,10,6,2]
for m in range(16,20):
 t=7*m+3
 def cell(x):
  if x<4*m+2:return int(x==4*m-4)
  z=t-x
  assert z>=2 and 7*z-11<=3*t+2
  return (table[(z-2)%12]>>(t%4))&1
 def wait(x):
  return 0 if not cell(x) else 1+(cell(x-1)!=cell(x+1))
 assert ''.join(str(wait(4*m-2+2*i)) for i in range(12))=="000112200112"
print("wall phases checked")
