"""Turn the (36,5) front into a finite-word expression and test the edge."""
import json
from front36 import fire, core, outer, pair
from pathlib import Path
if not __debug__: raise RuntimeError('Run without -O')
def segment(i0, i1, fn=fire):
    return ''.join(pair(i,24,fn) for i in range(i0,i1))
B=segment(1,11,core)
U=segment(1,64)
V=segment(64,218)
assert segment(0,1)== '10' and (len(B),len(U),len(V))==(20,126,308) and V[0]=='1'
# Products taken from left to right. Even indices give fixed words.
terms=['1',(V*13)[::-1],U[::-1],(B*77)[::-1],(B*2)[::-1]+'010'+B*2,B*77,U,V*13,'1']
data=dict(T=168,p=5544,kh=[[2,1]],B=B,U=U,V=V,fixed=terms[::2],repeat=terms[1::2])
Path('template.json').write_text(json.dumps(data,indent=2)+'\n')
def row(s):
    return ''.join(w*(s if i%2 else 1) for i,w in enumerate(terms))
def right(t,z):
    if z==0:return 1-t%2
    if z==1:return 0
    return ([5,3,1,10,9,8,5,12,4,10,6,2][(z-2)%12]>>(t%4))&1
def per(n): return int(outer[(n+2251)%616])
def mismatch(n0,t):
    # n0 is the argument at the even site with z=t mod 2.
    return next(z for z in range(t%2,617,2)
                if 1-per(n0+18*(z-t%2))!=right(t,z))
for s in range(5):
    t=168+5544*s
    w=row(s)
    r=''.join(pair(j,t) for j in range(t//2+1))[:t+1]
    assert w==r[:0:-1]+r
    z=next(z for z in range(3*t//7+1) if int(w[-1-z])!=right(t,z))
    print('sample',s,'t',t,'z',z,'front',w[-1-z],'seed',right(t,z))
print('direct end, s=0, s>=1, actual (right to left)',row(0)[::-1][:22],row(1)[::-1][:22],''.join(str(right(168,z)) for z in range(22)))
# For all possible relative offsets of the outer phase and all actual edge phases.
Z=max(mismatch(a,t) for a in range(616) for t in range(4))
H=max((2180+18*Z+12)//13,(7*Z+2)//3)
print('all offsets, even-site disagreement z <=',Z,'all t >=',H)
a=1<<(2*H+3)
for t in range(H):
    if t>=17:
        r=''.join(pair(j,t) for j in range(t//2+1))[:t+1]
        assert int(r[::-1],2)!=((a>>(2*H+3))&((1<<(t+1))-1)),t
    a=(((~(a|(a<<1)|(a>>1)))|(a&((a<<1)^(a>>1))))&((1<<(4*H+7))-1))
print('same-time coincidence excluded t=17..',H-1,'by direct evolution')
