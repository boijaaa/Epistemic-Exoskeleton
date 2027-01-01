"""Compare one real 48-cell reduction with the closest genuine earlier prefix."""
import numpy as np
from line import C,X
from peel import prefix,decode
from tri import D,Q
def shrink(s):
    w=[s[i:i+3]for i in range(0,len(s)-2,3)]
    L=prefix(w); pairs=[w[j]+w[j+1]for j in range(0,L-1,2)]
    if len(pairs)<3:return
    if pairs[0]in Q:
        assert all(a in Q and a!=b for a,b in zip(pairs,pairs[1:]))
        j=0
    else:
        I={v:k for k,v in D.items()};arcs=[I[a]for a in pairs]
        assert all(a[1]==b[0]for a,b in zip(arcs,arcs[1:]))
        path=arcs[0][0]+''.join(a[1]for a in arcs)
        assert len({i%2 for i,x in enumerate(path)if x=='1'})<=1
        j=next((i for i in range(len(path)-2)if path[i]==path[i+2]),None)
        if j is None:
            assert len(path)<=5
            return
    if 2*j+4>L-2:return
    y=s[:6*j]+s[6*j+12:]
    a=decode(w);b=decode([y[i:i+3]for i in range(0,len(y)-2,3)])
    assert a[0]-b[0]==4 and a[1]-b[1]==12 and a[2:]==b[2:]
    return y,j
def search(t,y):
    raw=np.memmap('center.bin',mode='r',dtype='<u8').reshape(-1,2)[:(t-11)//2]
    a=raw[:,0];b=raw[:,1]
    z=~(a|b);h=a&(((a<<1)|((a>>1)&1))^(a>>1))
    u=sum((x=='0')<<i for i,x in enumerate(y));v=sum((x=='2')<<i for i,x in enumerate(y))
    diff=(z^u)|(h^v)
    best=diff&(-diff)
    i=int(np.argmax(best));same=int(best[i]).bit_length()-1
    return 2*i+11,same
if __name__=='__main__':
 import csv
 for row in csv.DictReader(open('high.csv')):
    t=int(row['time'])
    result=shrink(C(t-9))
    if not result:continue
    y,j=result
    T,n=search(t,y)
    assert y[:n]==C(T-9)[:n]
    print(t,row['width'],j,T,4*(64-len(C(T).lstrip('0')))-1,n,y[:24],C(T-9)[:24],flush=True)
