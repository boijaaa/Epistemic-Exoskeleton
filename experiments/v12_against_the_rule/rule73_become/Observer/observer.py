"""Check the observation-radius identity and the obstruction from powers of 2."""
from selfscale import f, Y
from itertools import product
from edges import update
from math import comb
def iterate_string(row):
    return tuple(f(a,b,c) for a,b,c in zip(row,row[1:],row[2:]))
def D(row):
    return tuple(a^b for a,b in zip(row,row[1:]))
def test():
    row=(1,)
    best=0
    bycolor=[set(),set()]
    for t in range(2501):
        pad=(t%2,)*12
        v=pad+row+pad
        pos=t+12
        assert v[pos]==int(t%2==0)
        w=iterate_string(v)
        u=D(v)
        assert all(update(a,b,c,(i-pos+1)%2)==d for i,(a,b,c,d) in enumerate(zip(u,u[1:],u[2:],D(w))))
        r=u[pos:].index(1)
        bycolor[v[pos]].add(r)
        if t%2:
            assert r%2==1 and D(w)[pos-1:].index(1)==r-1
            if r>best:
                assert prev==0
                best=r
        elif t and r:
            assert r==prev-1
            assert D(w)[pos-1:].index(1)==r-1
        prev=r
        row=w[10:-10]
    # r is the number of zeros before the first discrepancy.
    assert not (bycolor[0]&bycolor[1])
    assert best==max(bycolor[0])==max(bycolor[1])+1
    print('Direct steps 0..2500, alternating edge rule and center radii OK, smallest length',best)
    for k in range(11):
        n=1<<k
        assert [j for j in range(n+1) if comb(n,j)%2]==[0,n]
    for k in range(8,24):
        t=1<<k
        band=[Y(t,d) for d in range(t//8-11,t//8+1)]
        assert len(set(band))==2
        assert band[0:10]!=band[2:12]
    print('Powers of two: binomial parity and exterior band examples OK')
def record(path):
    from struct import iter_unpack
    with open(path,'rb') as f0: data=f0.read()
    fk=0
    events=0
    peak=0
    for m,(z,w) in enumerate(iter_unpack('<QQ',data)):
        assert z&1 and not z&w
        k=(z^(z+1)).bit_length()-1
        assert 1<=k<64
        if fk<=1: events+=1
        else: assert k==fk-1
        if k>peak:
            peak=k
            print('time',2*m+1,'width',4*k-1,'length',2*k-1)
        fk=k
    assert m==5999999 and events==3603951 and peak==19
    print('Through time 12000000, collisions',events,'maximum width',4*peak-1,'minimum length',2*peak-1)
if __name__=='__main__':
    import sys
    test()
    if len(sys.argv)>1: record(sys.argv[1])
