"""Direct rule 73, no clocks, initialized with finitely many black cells.
Check the two-sided construction for all residues and h=0..96.
"""
from itertools import product
def test(h,c):
 block='110111' if c in (3,5) else '000001'
 tail=['0001','00001','','11011','0000011','110111','00000101','000001001'][c]
 a=block*h+tail
 k=9*h+c
 n=6+2*k+3
 radius=max(2*len(a),n+2)
 row=1<<radius
 for j,v in enumerate(a,1):
  if v=='1':row|=1<<(radius-2*j)|1<<(radius+2*j)
 assert row.bit_count()==1+2*((5 if c in (3,5) else 1)*h+[1,1,0,4,2,5,2,2][c])
 mask=(1<<(2*radius+1))-1
 fire=[]
 for t in range(n+1):
  if t>=3 and not (row>>(radius+2)&1):fire.append(t)
  L,R=row<<1,row>>1
  row=((~(L|row|R))|((L^R)&row))&mask
 assert fire==[3,*range(6,6+2*k+1,2),n]
if __name__=='__main__':
 for h,c in product(range(97),range(8)):test(h,c)
 print('776 direct Rule 73 tests passed. Largest k =',9*96+7)
