from first import *
import sys
def check(W,y):
    I,J=417426,5501478
    S,T=parse(y);q=int(np.searchsorted(S,I));r=int(np.searchsorted(S,J))
    assert S[q]==I and S[r]==J and W[I]==W[J]
    print('Outer',I,J,'T',q,r,'period',r-q)
    P=T[:r]+T[q:q+11]
    ids={}
    for i in range(r):
        v=tuple(P[i:i+11])
        if v in ids:
            print('repeat',ids[v],i)
            assert P[ids[v]+11]==P[i+11]
        ids[v]=i
    assert len(ids)==r-1
    print('Unique 11s',len(ids))
    h=0
    while y[I+h]==y[J+h]:h+=1
    print('splice first error at',J+h,'delay',h,'generated',y[I+h],'actual',y[J+h])
    for n,u,v in base(T):
        a,b=S[u],S[v];c,d=S[u+10],S[v+10]
        assert q<u<v<r and c-a==d-b and np.all(y[a:c]==y[b:d]) and (b-a)%3==0
        dist=[(z & -z).bit_length()-1 if z else 64 for z in (W[a:c]^W[b:d]).tolist()]
        z=max(dist);m=dist.index(z)
        assert 0<m<c-a and W[a+m]%(1<<z)==W[b+m]%(1<<z)
        print('V',n,'width',z,'at',m,'params',a+m,b+m,'block',v-u, 'samples',b-a,'width at start',dist[0])
        assert z>=51
        assert np.array_equal(y[a:a+m],y[b:b+m])
        assert np.array_equal(y[a+m:c],y[b+m:d])
        # exactly two repeated copies of the inner loop, with a fresh outer exit
        B=np.concatenate((y[:a+m],y[a+m:b+m],y[a+m:b+m],y[b+m:J],y[I:I+12]))
        assert B[:a].tobytes()==y[:a].tobytes()
        S2,T2=parse(B)
        assert T2[:r+v-u]==T[:u]+T[u:v]*2+T[v:r]
        assert T2[u:u+10]==T2[v:v+10]==T2[2*v-u:2*v-u+10]
        assert T2[u+10]==T2[v+10]!=T2[2*v-u+10]
if __name__=='__main__':
    y=np.fromfile('words.bin','B')[:5501800]&1
    W={int(i):int(v,16) for i,v in (line.split()for line in Path('cuts.txt').read_text().splitlines())}
    if len(sys.argv)>1:
        data=np.memmap(sys.argv[1],'<u8','r')
        assert all(data[i]==v for i,v in W.items())
    S,T=parse(y)
    need={417426,5501478}
    for _,i,j in base(T):
        for u in [i,j]:need.update(range(S[u],S[u+10]))
    assert set(W)==need
    a=np.zeros(len(y),dtype='<u8')
    for i,v in W.items():
        assert (v&1)==y[i]
        a[i]=v
    check(a,y)
