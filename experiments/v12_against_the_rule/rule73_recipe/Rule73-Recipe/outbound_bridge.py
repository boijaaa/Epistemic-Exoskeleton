"""Universal reference orbit for outward launches. Offsets start at relative time 0
(odd absolute time). A launch of N steps fixes J_i at 3i <= u <= 5N+1-2i,
0 <= i <= N. For i=0 we can additionally infer later J0 from even-time J1.
The reference is not a black-seed orbit.
"""
from sys import argv
if not __debug__:raise RuntimeError('Keep checks enabled')
def reference(h):
    v=(0,0)+(1,0)*(h+2)
    for u in range(h+1):
        yield {i for i,(a,b) in enumerate(zip(v,v[1:])) if a==b==0}
        v=(1-v[0],)+tuple(y-1 if y else 1+((x==0)^(z==0)) for x,y,z in zip(v,v[1:],v[2:]))
H=125
J=list(reference(H))
print('J1 at',*[u for u,x in enumerate(J[:64]) if 1 in x])
def check(n,pairs):
    for i,u in pairs:
        assert 0<=i<=n and 3*i<=u<=5*n+1-2*i and i in J[u]
    print('N >=',n,*(f'J{i}(+{u})' for i,u in pairs))
check(10,[(j,52-3*j) for j in range(5,0,-1)])
assert 0 in J[52]
print('J1(+49) also forces J0(+52) since t+49 is even.')
check(13,[(j,54+3*j) for j in range(3)])
check(24,[(j,102-3*j) for j in range(3,-1,-1)]+[(j,102+3*j) for j in range(1,4)])
if len(argv)>1:
    from mmap import mmap,ACCESS_READ
    from struct import unpack_from
    f=open(argv[1],'rb')
    A=mmap(f.fileno(),0,access=ACCESS_READ)
    def hit(i,u):return (unpack_from('<Q',A,8*u)[0]>>i)&3==3
    n=len(A)//8-2
    hits=0
    # Read odd launch candidates; faster C++ program may substitute for this test.
    for t in range(1,n-80,2):
        if not hit(0,t) or not hit(1,t+3) or not hit(2,t+6):continue
        N=2
        while hit(N+1,t+3*N+3):N+=1
        assert N<24
        for i in range(N+1):
            for u in range(3*i,5*N+2-2*i):
                assert hit(i,t+u)==(i in J[u])
        hits+=1
    print('matched launches (last 80 steps omitted)',hits)
