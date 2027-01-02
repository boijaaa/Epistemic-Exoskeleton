"""Exact integer arithmetic for Boundary.combined. This does not search for words."""
from sys import argv

def bounds(b,m):
    if not 2<=m<b:
        raise ValueError('Use 2 <= m < b')
    k=m//2
    i=(k-1).bit_length()
    C=2*k-1+2**i+(b-1-i)*k
    penalty={(41,20):1,(42,20):0}.get((b,k),2)
    E=(3*k*b-k*(k-1)//2+b+penalty)//3
    def lower(cap):
        return 1+2*m*b-(m*cap//(2*k))
    return lower(C),lower(E),max(lower(C),lower(E))

if __name__=='__main__':
    if len(argv)>1:
        x,y,z=bounds(*map(int,argv[1:]))
        print('previous',x,'new expression',y,'combined lower bound',z)
    else:
        print('base,multiplier,previous,combined,improvement')
        for b in range(3,1001):
            x,y,z=bounds(b,b-1)
            if b>=41:assert z>x
            print(b,b-1,x,z,z-x,sep=',')
