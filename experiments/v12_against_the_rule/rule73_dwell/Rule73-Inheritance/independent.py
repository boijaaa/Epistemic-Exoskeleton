"""Independent packed-word comparison. No suffix order from the C++ code is used."""
from itertools import combinations,groupby
from pathlib import Path
import numpy as np, csv
if not __debug__:raise SystemExit('Assertions required')
z=Path('words.bin').read_bytes()
y=z.translate(bytes(48+(i&1)for i in range(256)))
n=len(y);assert n==5500000
cuts=Path('clock-cuts.txt').read_text().splitlines()
for line in cuts:
    m,p=line.split();m=int(m);p=int(p,16)
    for k in range(3):
        assert ((p>>(61-k))&1)==1-((z[m]>>(2*k+1))&1),(m,k)
print(len(cuts),'published entries verified, three even sites each')
nz=254
keys=np.ascontiguousarray(np.packbits(np.lib.stride_tricks.sliding_window_view(np.frombuffer(y[:-1],'B')&1,nz),axis=1)).view('V32').ravel()
idx=keys.argsort()
s=keys[idx]
hits=np.where(s[:-1]==s[1:])[0]
groups={}
for _,g in groupby(enumerate(hits),lambda v:int(v[1])-v[0]):
    j=[k for _,k in g]
    groups[j[0]]=idx[j[0]:j[-1]+2].tolist()
pairs=[]
for pos in groups.values():
 for i,j in combinations(sorted(pos),2):
    if i>0 and y[i-1]==y[j-1]:continue
    h=nz
    while j+h<n and y[i+h]==y[j+h]:h+=1
    if j+h==n:continue
    if y[i+h]==49:i,j=j,i
    kind={(63,127):'A',(34,2):'B'}[z[i+h-7],z[j+h-7]]
    pairs.append((h,kind,i,j,max(i,j)+h+1))
pairs.sort(key=lambda r:r[-1])
print('maximal matches',len(pairs))
for row in pairs:print(row)
with open('matches.csv','w',newline='')as f:
 o=csv.writer(f);o.writerow('length type start0 start1 exclusive_end'.split());o.writerows(pairs)
path=[(254,534350,838631),(269,1777626,3526214),(271,4286971,4598473)]
cut=0
for d,i,j in path:
    assert cut<=i and i+d<j and (d,'A',i,j,j+d+1) in pairs
    assert y[i+d:i+d+3]==b'010'and y[j+d:j+d+3]==b'100'
    cut=j+d+1
    print('A',d,i,j,'split times',7*(i+d)+3,7*(j+d)+3)
for (e,i,_),(d,j,_) in combinations(path,2):
    print('common suffix',e,d,next(l for l in range(e) if y[i+e-1-l]!=y[j+d-1-l]))
