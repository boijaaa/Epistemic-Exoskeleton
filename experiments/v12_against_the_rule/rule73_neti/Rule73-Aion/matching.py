"""Check the record, the first-repeat ladder and the numerical preperiod test."""
from pathlib import Path
from csv import DictReader,writer
import sys
b=Path('y.bits').read_bytes()
assert len(b)==1150000
y=bytes(v for byte in b for v in [(byte>>i)&1 for i in range(8)])
assert len(y)==9200000
g=2986556
assert y[-130:]==y[-130-g:-g] and y.find(y[-131:],0,len(y)-1)<0
print('Last 130 repeat, last 131 unique, bound',len(y)-130)
i,j=884333,3196140
assert y[i-46:i+182]==y[j-46:j+182] and y[i-47]!=y[j-47] and y[i+182]!=y[j+182]
assert y[i+177:i+183]==bytes([1,0,0,1,0,1]) and y[j+177:j+183]==bytes([1,0,0,1,0,0])
print('Pair 884333 3196140 has 46 matching earlier observations and 182 from the seam')
L=list(DictReader(open('ladder.csv')))
assert len(L)==108
for d,r in enumerate(L[:107],1):
 a,c,h=[int(r[key]) for key in ('first','second','split_after')]
 assert int(r['width'])==d and y[a:a+h]==y[c:c+h] and y[a+h]!=y[c+h]
 assert d<46 or h>(d+47)//3
assert L[-1]['distinct']=='5501750'
print('First repeats at widths 1..107 diverge')
if 'generate' in sys.argv:
 with open('wall512.bin','rb') as f:
  def get(k):
   f.seek(64*k);return int.from_bytes(f.read(64),'little')
  with open('pair107.csv','w') as o:
   w=writer(o);w.writerow('h first second depth y_A y_B z_A z_B'.split())
   for h in range(-47,183):
    a,c=get(i+h),get(j+h);z=a^c
    w.writerow([h,i+h,j+h,(z&-z).bit_length()-1,a&1,c&1,(a>>3)&1,(c>>3)&1])
  for d,r in enumerate(L[:107],1):
   a,c=[int(r[key]) for key in ('first','second')]
   assert not (get(a)^get(c))&((1<<d)-1)
  for t in [3682486,3873625]:
   print('W6',t,get(t)&63)
  assert get(3682486)&63==11 and get(3873625)&63==43
A=list(DictReader(open('pair107.csv')))
assert [int(r['h'])for r in A if int(r['depth'])>=107]==[0,1,2]
assert int(A[47+177]['depth'])==3
print('Only shifts 0,1,2 have width >=107 between h=-47 and h=182')
p,q=3682486,3873625
assert y[p-113:p+114]==y[q-113:q+114] and y[p-114]!=y[q-114] and y[p+114]!=y[q+114]
print('227 matching observations despite distinct sixth cells')
