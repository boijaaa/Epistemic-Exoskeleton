from first import parse,base
from pathlib import Path
import numpy as np,sys
W=np.memmap(sys.argv[1],'<u8','r')
w=(W&127).astype('B')
S,T=parse(w&1)
K={417426,5501478}
for _,i,j in base(T):
    for a in (i,j):K.update(range(S[a],S[a+10]))
s=''.join(f'{i} {int(W[i]):016x}\n' for i in sorted(K))
if len(sys.argv)>2 and sys.argv[2]=='write':
    Path('cuts.txt').write_text(s)
    w.tofile('words.bin')
else:
    assert s==Path('cuts.txt').read_text()
    assert np.array_equal(w,np.fromfile('words.bin','B'))
if len(sys.argv)>2 and sys.argv[2]!='write':
    x=np.memmap(sys.argv[2],'<u8','r').reshape(-1,17)[:,-1]
    z=x.byteswap().copy()
    for k,p in [(1,0x5555555555555555),(2,0x3333333333333333),(4,0x0f0f0f0f0f0f0f0f)]:
        z=(z&p)<<k | (z>>k)&p
    assert len(z)==1323886 and np.array_equal(z,W[:len(z)])
    print('All 64 cells in the first',len(z),'samples verified from direct CA')
