"""Verify joint counts by independent sorting and sample bits by scalar rule 73."""
import numpy as np, csv
x=np.fromfile('bits.bin',dtype='<u8').reshape((-1,2))
assert len(x)==1000000-31
t=np.arange(32,len(x)+32,dtype=np.int64)
assert np.all((x[:,0]&1)==(t+1)%2)
z=1
start=0
for m in range(2,1001):
    for s in range(start,7*m+3):
        lo=(z<<1)|((z>>1)&1); hi=z>>1
        z=((lo^hi)&z)|~(lo|hi|z)
    start=7*m+3
    if m>=32:
        for j,a in enumerate([0,2*m-64]):
            bits=sum((1-((z>>(2*(a+i)))&1))<<i for i in range(64))
            assert bits==int(x[m-32,j])
rows=list(csv.DictReader(open("pairs.csv")))
for k in [16,20,24]:
    c=x[:,0]&((1<<k)-1);w=x[:,1]>>(64-k)
    key=(((c<<k)|w)<<3)|(t.astype(np.uint64)&7)
    I=np.argsort(key,kind="stable"); a=key[I]; b=np.flatnonzero(a[1:]==a[:-1])
    hits=0;middle=0
    for j in b:
        u=int(I[j]);end=int(j)+1
        while end<len(a) and a[end]==a[j]:
            v=int(I[end])
            if v-u>=144:
                hits+=1
                if w[(u+v)//2]==w[u]:middle+=1
            end+=1
    row=next(r for r in rows if int(r['width'])==k)
    assert hits==int(row['both_pairs']) and middle==int(row['both_and_middle_wall'])
    print(k,hits,middle)
print('OK')
