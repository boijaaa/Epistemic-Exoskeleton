"""Check the finite inconsistency and the ordered link interventions."""
import sys, struct

if not __debug__:
    raise RuntimeError("assertions required")

tau=15_757_808
v=tau+3
sigma=tau+69
x,y=7620242999116828737,10392413790710442666
prefix='110011001100110011001101'
if len(sys.argv)>1:
    with open(sys.argv[1],'rb') as fp:
        fp.seek(v*8)
        assert struct.unpack('<QQ',fp.read(16))==(x,y)
        fp.seek(0)
        z=0
        for a, in struct.iter_unpack('<Q',fp.read(v*8)):
            z ^= a&(a>>1)
        assert ''.join(str(z>>i&1) for i in range(24))==prefix
K=list(map(int,prefix))
L=next(i for i in range(1,24) if K[i]^K[i-1]!=(i+1)%2)-1
assert L==22
print('v',v,'K',prefix,'L',L)

class ParityForest:
    def __init__(self,n):
        self.p=list(range(n))
        self.d=[0]*n
    def find(self,x):
        if self.p[x]==x:
            return x,0
        y,d=self.find(self.p[x])
        return y,d^self.d[x]
    def add(self,x,y,bit):
        i,a=self.find(x)
        j,b=self.find(y)
        if i==j:
            return (a^b)==bit
        self.p[i]=j
        self.d[i]=a^b^bit
        return True

for i in range(1,L+1):
    h=ParityForest(L+2)
    for j in range(L+1):
        assert h.add(j,L+1,K[j])
    # To satisfy g <= 68 some edge up to and including 22 must disagree.
    assert not h.add(i-1,i,i%2)
print('inconsistent alternatives',L)

def first(cut=0):
    a,b=x,y
    for t in range(v,v+111):
        if a&6==6:
            return t+1
        z=~(b | (a & (((a<<1)|((a>>1)&1)) ^ (a>>1))))
        if cut and t==sigma+2-3*cut:
            assert (a>>cut)&3==3 and (a>>(cut-1))&1==0
            assert not (z>>cut)&1
            z ^= 1<<cut
        a,b=b,z&((1<<64)-1)
    return None

assert first()==sigma
print('cut edge, time, next black offset from sigma (None if beyond test)')
for i in range(L,1,-1):
    t=first(i)
    assert t is None or t>=sigma+2
    print(i,sigma+2-3*i,None if t is None else t-sigma)

