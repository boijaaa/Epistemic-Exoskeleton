from prove import prove,save
from hm7 import U
from pathlib import Path
import numpy as np
H=16807
M=179061
def history(allowed, table):
    c=np.fromfile('suffixes.bin',dtype='<u2')
    assert len(c)==7**7 and max(c)<1024
    def code(s):return int(s[::-1],2)
    assert set(np.unique(c))==set(map(code,allowed))
    for s,w in table.items():
        loc=np.flatnonzero((c[:-7]>>3)==code(s))
        assert len(loc)
        for k,b in enumerate(w):assert ((c[loc+k]>>9)==int(b)).all()
    a,b=c[:-49],c[49:]
    i=np.flatnonzero(((a>>3)==code('0111111')) & (b==1023))
    j=np.flatnonzero((a>>3)==(b>>3))
    first=j[np.searchsorted(j,i)]-i
    sub=a[i]==code('0000111111')
    assert len(i)==2156 and sum(sub)==1065
    assert first.min()==9 and first[sub].min()==12 and first[i==M].item()==97
    assert (a[M],b[M])==(1008,1023)
    for d,h in enumerate([7,6,5,2,2,1,0],1):
        v=np.flatnonzero(a>>(10-d)!=b>>(10-d))
        assert np.all(v[np.searchsorted(v,i)]-i==h)
    assert all((a[M-k]>>3)==(b[M-k]>>3) for k in range(1,49))
    save('pairs','m time_A time_B W10_A W10_B first_same_W7_delay',
        [[int(m),7*int(m)+3,7*int(m)+346,f'{a[m]:010b}'[::-1],'1111111111',int(delay)*7]for m,delay in zip(i,first)])
    print('pairs',len(i),'first earliest',i[first==9][0],i[sub&(first==12)][0],'median',np.median(first)*7)
    return c
def step(x):return ~(x|x<<1|x>>1) | (x & (x<<1 ^ x>>1))
def bits(x,start,n):return f'{(x>>start)&((1<<n)-1):0{n}b}'[::-1]
def flips(all18,c):
    data=Path('snapshots.bin').read_bytes()
    cut=8*(1253430//64+1)
    R=2*H+32
    mask=(1<<(2*R+1))-1
    A,B=[(int.from_bytes(v,'little')>>(x-R))&mask for v,x in zip([data[:cut],data[cut:]],[716233,716429])]
    one=1<<R;five=31<<(R-4)
    assert (A^B)&five==five
    V=[A,B,A^one,B^one,A^five,B^five]
    assert [bits(v,R-11,18) in all18 for v in V]==[True,True,False,False,False,False]
    growth=[];win=[];fail=[None]*4
    for h in range(H+1):
        d,r=divmod(h,7)
        left=R+4*d+U[r]
        a,b,a1,b1,a5,b5=V
        if not r:
            assert ((a>>(left-3))&1023)==c[M+d] and ((b>>(left-3))&1023)==c[M+49+d]
        if h<=700:
            w=[bits(v,left,7)for v in V]
            win.append([h,*w,sum(x!=y for x,y in zip(*w[:2]))])
            for z in range(4):
                if fail[z]==None and w[2+z]!=w[1-z%2]:fail[z]=h
        da,db=a^a1,b^b1
        cone=((1<<(2*h+1))-1)<<(R-h)
        assert not ((da|db)&~cone)
        growth.append([h,da.bit_count(),db.bit_count(),((a^b)&cone).bit_count()])
        V=[step(v)&mask for v in V]
    assert fail==[2,6,27,38]
    assert growth[-1]==[H,8149,8062,10118]
    assert min(row[0] for row in win[1:] if row[0]%7==0 and row[-1]==0)==679
    save('growth','delay A_flip B_flip natural_in_cone',growth)
    save('windows','delay A B A_flip B_flip A_five B_five natural_Hamming',win)
    print('First failures to mimic opposite W7',fail)
    for h in (0,1,7,14,21,49,343,2401,H):print(growth[h])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required.')
    states,allowed,dictionary=prove()
    flips(states,history(allowed,dictionary))
