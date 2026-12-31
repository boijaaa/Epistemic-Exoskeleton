"""Universal witnesses for rings of length 12k with k >= 2."""
from itertools import product
from word import A,B,advance,shift
# The length-24 deep witness is from Rule73-Ascent/past/period.txt.
P='002122110020001111221121'
pieces={
    3:'021000111122002201100201111110120220',
    5:'021000111120100000111202100101110000100011211201111110120220',
    7:'021000111120110111002021201100022000011121220001111210000020210000000001111110120220'
}

def ring(k):
    if k<2: raise ValueError('k >= 2 required')
    if k%2==0:return P*(k//2),145
    # Either k is 3, 5 or 7 or we can subtract 6 repeatedly.
    s,r=divmod(k-3,6)
    assert r in (0,2,4)
    x=pieces[3+r]+pieces[3]*(2*s)
    return shift(x,4),25

def main():
    if not __debug__:raise RuntimeError('Do not use -O')
    assert advance(P,145)==A*4
    for j,x in pieces.items():
        assert len(x)==12*j>25
        print(j,x)
    # The central block is insulated from everything beyond its two neighbors.
    for left,mid,right in product(pieces.values(),repeat=3):
        z=advance(left+mid+right,25)
        assert z[len(left):len(left)+len(mid)]=='100000'*(len(mid)//6)
    print('all 27 neighborhoods verified')
    for k in range(2,13):
        x,d=ring(k)
        assert len(x)==12*k
        assert advance(x,d)==A*(2*k)
        assert advance(shift(x,3),d+1)==B*(2*k)
        print(len(x),d,d+1)
if __name__=='__main__':
    main()
