"""Check the finite parts of the wall reduction using wall73.lean's table."""
from itertools import product
tab=[5,3,1,10,9,8,5,12,4,10,6,2]
def bit(z,t):return (tab[(z-2)%12]>>(t%4))&1
for t in range(4):
    assert all(any(bit(12+i,t)!=bit(12+i+j,t) for i in range(12)) for j in range(1,12))
    m=80+t
    s=7*m+3
    def cell(x):
        if x<4*m+2:return int(x==4*m-4)
        assert s-x>=2 and 7*(s-x)-11<=3*s+2
        return bit(s-x,s)
    assert ''.join(str(cell(4*m-4+i)) for i in range(17))=='10000000101011100'
    assert [i for i in range(-2,68) if cell(4*m+i)!=cell(4*m+i+12)]==[-2]
    def wait(i):
        x=2*i
        if not cell(x):return 0
        return 1+int(cell(x-1)!=cell(x+1))
    assert [wait(2*m-1+i) for i in range(30)]==[0]+[i//2%3 for i in range(29)]
seen=[set() for _ in range(7)]
for inputs in product(range(2),repeat=5):
    a=[0]+[i//2%3 for i in range(29)]
    for e,left in enumerate((0,)+inputs+(0,)):
        k=int(e>=4)
        seen[e].add(''.join(map(str,a[k:k+18])))
        z=[int(not left)]+a
        a=[x-1 if x else 1+((z[i-1]==0)^(z[i+1]==0)) for i,x in enumerate(z[1:-1],1)]
for e,words in enumerate(seen):
    assert len(words)==1
    print(e,7*(-1+(e>=4))-2*(3+e),next(iter(words)))
