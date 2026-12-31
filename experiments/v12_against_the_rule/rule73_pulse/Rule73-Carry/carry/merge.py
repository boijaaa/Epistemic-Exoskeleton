"""Local collision and optional reconstruction of a block count."""
from identify import step

def blocks(k,read_fire):
    """Called only for a valid run. read_fire(i) is measured on the earlier row s."""
    assert k>=0 and k%9!=8
    q,r=divmod(k,9)
    return q + (r>4 or (r==4 and bool(read_fire(6*q+6))))

def cells(w):
    return ''.join(str(int(w[i:i+3] in ('000','011','110'))) for i in range(len(w)-2))
def clock(w):return ''.join(map(str,w))
def main():
    pair=['0'*8+b+'0'*8 for b in ('10101','11111')]
    for t in range(4):
        print('cells',t,*pair)
        assert (pair[0]==pair[1])==(t==3)
        pair=[cells(a) for a in pair]
    # At distance at least 3 from the changed odd cells, the exterior
    # cannot change in fewer than three steps. The strip includes all affected cells.
    for n in range(1,13):
        h=6*n
        histories=[]
        for tail in ('111','212'):
            a=[1]+list(map(int,'000001'*(n-1)+'00000'+tail))+[0]*(20*n+30)
            H=[a]
            for j in range(18*n+2):H.append(step(H[-1]))
            b=H[1]
            assert clock(b[1:h])=='211120'*(n-1)+'21112'
            k=9*n-5
            assert H[3][1]==H[6][1]==0
            assert all(H[6+2*j][1]==0 for j in range(k+1))
            assert H[6+2*k+2][1]>0 and H[6+2*k+3][1]==0
            assert blocks(k,lambda i:b[i]==0)==n-(tail=='212')
            histories.append(H)
        for j,(a,b) in enumerate(zip(*histories)):
            assert a[:h]==b[:h]
            assert (a==b)==(j>=3)
        print('n',n,'k',k,'block counts',n,n-1)
if __name__=='__main__':main()
