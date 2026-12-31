"""Python 3. Finite checks for Rule73-Return.md. No external modules."""
if not __debug__: raise RuntimeError("Do not disable assertions")
tab=[5,3,1,10,9,8,5,12,4,10,6,2]
def wave(z,t):return (tab[(z-2)%12]>>(t%4))&1
for m in range(4):
    for r in range(12):
        z,t=3*m+3-r,7*m+3-r
        # Only modular identities; the proof checks when this table applies.
        assert wave(z,t)==wave(z+3,t+3)==int(r%3!=0)
def witness(s,u,h):
    W=max(s,u-21*h)
    r=abs(s-u+21*h)
    assert r>0
    M=(W+3)//7
    a=int(u-21*h>s)
    j=M+3*h*(1-a)
    z=3*j+3-r
    if z<0 and (M+3*h*a)%2: M+=1
    j=M+3*h*(1-a)
    if 0<=3*j+3-r<=1:M+=1
    d=7*M+3-W
    j=M+3*h*(1-a)
    z=3*j+3-r
    assert 0<=d<=20 and 2*M-d-3>=1
    if z<0:assert (7*(M+3*h*a)+3)%2==1
    else:
        assert z>=2
        k=3 if r%3==0 else 0
        assert 7*(z+k)-11<=3*(7*j+3-r+k)+2
        assert wave(z+k,7*j+3-r+k)!=int(k==3)
    return M,d
N=1500
a=[1]+[0]*(N+4)
rows=[]
for t in range(N+1):
    rows.append(a)
    b=[a[1]]+a+[a[-1]]
    a=[int(4*x+2*y+z in (0,3,6)) for x,y,z in zip(b,b[1:],b[2:])]
def waits(t):
    return bytes(0 if not x else 1+y for x,y in zip(rows[t][::2],rows[t+1][::2]))
C={t:waits(t) for t in range(1,N-24,2)}
for t,c in C.items():
    assert max(i for i,x in enumerate(c) if x!=1)==(t+1)//2
assert next(t for t,c in C.items() if c[1:7] in (bytes([0,0,1,0,0,0]),bytes([2,1,1,1,2,0])))==93
count=0
for s in range(93,501,2):
    for u in range(s+2,901,2):
        for h in range(1,13):
            if u-s==21*h:continue
            M,d=witness(s,u,h)
            l=2*M-d-3
            b=2*M+d+4
            assert C[s][l:b]!=C[u][l+6*h:b+6*h]
            count+=1
print('Modular checks: 48. Actual orbit cross-checks:',count)
