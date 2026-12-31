"""Reproduce the HM/ATLAS map. Check carry bits by a separate projected evolution."""
from atlas import project,compact,check_orbit,tick,raw,at
from itertools import product
if not __debug__:raise RuntimeError
D,N=project()
H,C=compact(D,N)
print('rows',len(H),len(C[0]),len(C[1]))
check_orbit(H,C,1100)
# Five initial rows in projection. Rows of the true orbit are used for checks only.
n=1100
X=raw(n)
z={}
for j in range(-n//3-6,n//3+7):
    w={0:'10101',1:'01000'}.get(abs(j),'01010')
    z[j]=tuple(map(int,w[0 if j%2 else 1:]))
P=[[],[],[],[],[]]
for t in range(4,n+1):
    for i in range(len(P)):
        P[i].append(z[2*i+1][0])
        assert P[i][-1]==at(X,t-4,6*i+3)
    if t==n:break
    r=max(12,t//3+3)
    new={j:tick(z,j,C) for j in range(-r,r+1)}
    for j in (-r-1,-r-2,r+1,r+2):
        if j in z:new[j]=tuple(v%2 for v in range(t-2-j%2,t+2))
    z.update(new)
S=[j for j,b in enumerate(P[0]) if b]
for a,b in zip(S,S[1:]):
    g=b-a;W=(g+4)//9
    if a+3>=len(P[0]):continue
    assert W<5
    for i in range(W+1):
        assert (P[i][a:a+4]==[1,0,0,0])==(i<W)
        if i<W:assert P[i].index(1,a+1)-a==g-9*i
    if g%18==14:
        q=(g+4)//18
        assert P[2*q][a-2]==1-at(X,a,12*q)
        print('projected',a,b,'extra',P[2*q][a-2])
print('projected gaps',len(S)-1)
# Verify the short vertical rule using all possible compatible endpoints.
for a,b,l,r in product(range(2),repeat=4):
    if l>a or r>b:continue
    z=(l,a,0,0,0,0,0,b,r);h=''
    for _ in range(5):
        h+=str(z[len(z)//2])
        z=tuple(int(x*4+2*y+w in (0,3,6))for x,y,w in zip(z,z[1:],z[2:]))
    assert h[1:]==('1000' if a!=b else '1001' if a else '1010')
    print('endpoints',a,b,'outside',l,r,h[1:])
