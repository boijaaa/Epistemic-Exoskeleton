"""Two infinite bounded continuations under two separate relaxations."""
import sys, struct
from seven.seven import ordinary, winning, group
from wall.bridge import summary, kernel

if not __debug__:
    raise RuntimeError("assertions required")

T=80_000_000
x,y=16546929634811567946,170432181986926725
if len(sys.argv)>1:
    with open(sys.argv[1],'rb') as f:
        assert f.seek(0,2)==(T+2)*8
        f.seek(T*8)
        assert (x,y)==struct.unpack('<QQ',f.read(16))

def decode(a,b):
    return [0 if a>>i&1 else 1 if b>>i&1 else 2 for i in range(35)]

def advance(a,b):
    return ~(b | (a & (((a<<1)|((a>>1)&1)) ^ (a>>1))))

A=[0 if x>>i&1 else 1 if y>>i&1 else 2 for i in range(64)]
a,b=x,y
for _ in range(4):
    A=ordinary(A)
    a,b=b,advance(a,b)
assert decode(a,b)==A[:35]
print('T+4', ''.join(map(str,A[:44])))
print('seven, counts at T+4',group(A[35:40]))
assert A[34]==0 and group(A[35:40]) in winning(5)
C=ordinary(A)
S=kernel(10,'counts')
print('ten, counts at T+5',summary(C[34:44],'counts'))
assert summary(C[34:44],'counts') in S

# The left 34 clocks are genuine. From T+4 the boundary bit 34 alternates.
K=34
a&=(1<<(K+1))-1
b&=(1<<(K+1))-1
u,p=545967,592524
last=-5
mx=0
head=[]
cycle_first=None
for j in range(u+p):
    assert a>>K==1-j%2 and b>>K==j%2
    if j==u:
        start=(a,b)
    if a&6==6:
        if j>=u and cycle_first is None:
            cycle_first=j+1
        mx=max(mx,j+1-last)
        last=j+1
        if len(head)<6: head.append(last)
    a,b=b,(advance(a,b)&((1<<K)-1))|((1-j%2)<<K)
assert start==(a,b)
# Include T..T+3 to verify there are no intervening earlier black times.
a,b=x,y
for _ in range(4):
    assert a&6!=6
    a,b=b,advance(a,b)
print('black offsets',head,'repeat at',u,u+p,'state',start,'max',mx,
      'wrap',cycle_first+p-last)
assert head[0]==5 and max(mx,cycle_first+p-last)==46

