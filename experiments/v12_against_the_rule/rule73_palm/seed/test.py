from struct import iter_unpack
import sys
n=int(sys.argv[2])
m=2*n+135
a=1<<m
mask=(1<<(2*m+1))-1
with open(sys.argv[1],'rb') as f:
 for t,(b,c,e) in enumerate(iter_unpack('<iiQ',f.read(16*(n+1)))):
    w=(a>>(m-t))&((1<<(2*t+1))-1)
    assert w.bit_count()==b and (w&(w>>1)).bit_count()==c,(t,b,c,w.bit_count(),(w&(w>>1)).bit_count())
    if t<600 or t%97==0:
        u=(a>>m)&((1<<128)-1)
        assert all(((u>>(2*i))^(e>>i))&1 for i in range(64)),t
    a=(~((a>>1)|a|(a<<1)) | (a&((a>>1)^(a<<1))))&mask
 assert t==n
 print(n+1,'raw rows OK')
