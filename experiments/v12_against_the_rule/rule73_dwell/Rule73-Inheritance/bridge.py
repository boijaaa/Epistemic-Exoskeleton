"""Two paths in the observed W64 graph. Only the prefix is the Rule 73 orbit.
An optional wall.bin from scan.cpp rechecks all stored cuts and the original overlap.
"""
from pathlib import Path
import sys
import numpy as np
if not __debug__:raise SystemExit('Assertions required.')
N=1323886
I,J=97030,1323890
C,F=534350,838631
u,v=C+77,F+77
w=np.fromfile('words.bin',dtype='B')
y=w&1
def macro(z,d):
    z=z<<11|0b10000000101
    for _ in range(7):
        z=~(z|z>>1|z>>2)|((z>>1)&(z^(z>>2)))
    return z&((1<<(d-3))-1)
def fmt(row):
    return format(int.from_bytes(row.tobytes(),'little'),'01088b')[::-1]
rows={int(i):s for i,s in [a.split()for a in Path('cuts.txt').read_text().splitlines()]}
assert set(rows)=={C,F,u,v,I,N-1}
if len(sys.argv)>1:
    X=np.memmap(sys.argv[1],'<u8','r').reshape(-1,17)
    assert X.shape==(N,17)
    assert all(fmt(X[m])==s for m,s in rows.items())
    rev=np.array([int(f'{j:07b}'[::-1],2)for j in range(128)],dtype='B')
    assert np.all(rev[X[:,-1]>>57]==w[:N])
    print('Full overlap: 1323886 W7 words OK')
data={k:int(s,2)for k,s in rows.items()}
for m,z in list(data.items()):
    for h in range(360):
        assert z&127==w[m+h]
        if m==N-1 and m+h==J:data[J]=z
        if m+h in data:assert (z^data[m+h])&((1<<(1088-3*h))-1)==0
        z=macro(z,1088-3*h)
for i,j,d,left,right in [(I,J,79,26,86),(u,v,64,77,177)]:
    z=data[i]^data[j]
    assert (z&-z)==1<<d
    assert (y[i-left:i+right]==y[j-left:j+right]).all()
    assert y[i-left-1]!=y[j-left-1] and y[i+right]==0 and y[j+right]==1
    print('join',i,j,'width',d,'left',left,'right',right)
assert (J-I)%4==0
V=y[C:C+254].tobytes()
G=y[u:v].tobytes()
T=V[77:]
assert G.startswith(T+b'\x00')and G.endswith(V[:77]) and y[v:v+178].tobytes()==T+b'\x01'
assert len(G)==304281 and len(T)==177
# W64 paths use the recorded prefix ending at J. The first repeats [I,J).
# Test the transient and all period phases for length-255 uniqueness.
p=np.r_[y[:J],y[I:I+254]]
rows255=np.lib.stride_tricks.sliding_window_view(p,255)[:-26]
keys=np.ascontiguousarray(np.packbits(rows255,axis=1)).view('V32').reshape(-1)
keys.sort()
assert len(keys)==J-26 and not np.any(keys[1:]==keys[:-1])
assert (y[C:C+254]==y[F:F+254]).all() and y[C+254]!=y[F+254]
print('Cycle has exact maximum 254. First wrong bit of the outer join at',J+86)
# All alternative paths obey the W64 transition dictionary.
# Only the end point of each substituted edge needs equality, checked above.
