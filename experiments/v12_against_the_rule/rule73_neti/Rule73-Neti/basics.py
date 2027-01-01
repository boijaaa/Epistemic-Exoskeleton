"""Check the local cancellation used in the 48-cell extension."""
from realchain import *
P='120010101002';B='120002'
assert phi('002','120','010')=='100'
assert phi('010','101','002')=='100'
assert phi('120','010','101')=='100'
assert phi('101','002','120')=='100'
assert phi('002','120','002')=='101'
for q in range(10):
 w=P*q+B
 for _ in range(3):w=advance(w)
 assert w=='100'*(4*q)+'101'
for a in product('012',repeat=6):
 if any(x==y for x,y in zip(a,a[1:])):continue
 if len({i%2 for i,v in enumerate(a) if v=='1'})>1:continue
 assert any(a[i]==a[i+2]for i in range(4))
print('Interfaces of the repeated word and the six-vertex return checked.')
