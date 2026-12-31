"""Rule 73: exact width for the forbidden center traces 9h-1. Python 3.10+."""
from itertools import product
if not __debug__:
    raise RuntimeError("Enable assertions")

def step(x,t,e):
    """x is the interior, clock 0 fires at odd times; e is the exterior firing bit."""
    z = (1 - t % 2,) + x + (1 - e,)
    return tuple(c - 1 if c else 1 + ((z[i-1] == 0) ^ (z[i+1] == 0))
                 for i,c in enumerate(x,1))

def words(w,exact):
    # Build the reachable -5 rows, then impose conditions on clock 1 backwards.
    V=set(product(range(3),repeat=w))
    # Arcs store occurrence of 0 on the left as odd parity t.
    G=[{x:{step(x,t,e) for e in (0,1)} for x in V} for t in range(2)]
    forward=set().union(*G[0].values())
    req={-3:0,-2:2,-1:1}
    req.update({t:t%2 for t in range(17)})
    if exact:req[17]=2
    U=V
    for t in range(max(req),-6,-1):
        U={x for x in V if req.get(t,x[0])==x[0] and not G[t%2][x].isdisjoint(U)}
    return sorted(''.join(map(str,x)) for x in U & forward)

def periodic(x,t):
    z=x[-1:]+x+x[:1]
    return tuple(c-1 if c else 1+((z[i-1]==0)^(z[i+1]==0)) for i,c in enumerate(x,1))

def force(h,d=0):
    """A free right boundary spoofs a k=9h-1+d trace."""
    x=(0,0,0,0,0,1)*h
    y=x[:6]
    seen=[]
    k=9*h-1+d
    for t in range(-6,2*k+4):
        if t<2: assert x==y*h
        if not x[0]: seen.append(t)
        if t<1:
            x=step(x,t,int(y[0]==0))
        else:
            x=step(x,t,int(t==1+2*d))
        y=periodic(y,t)
    assert [t for t in seen if t>=-3]==[-3]+list(range(0,2*k+1,2))+[2*k+3]

samples=[
    "1000000100",
    "0000010001001000000000010000",
    "1010000001010010000000000000100000101010000010000101010000",
]
def prefix(h,bits):
    # Starting from the genuine restriction of the single black seed.
    # Here the input bit specifies the exterior firing
    # when the rightmost clock fires.
    x=(0,)*(6*h)
    seq=[]
    for t,c in enumerate(bits):
        e=int(c)
        seq.append(str(e))
        x=step(x,t,e)
    assert len(bits)%2==0
    a=tuple(map(int,'000001' if h<3 else '112111'))
    assert x==a*h
    seen=[]
    k=9*h-1
    for t in range(-6,2*k+4):
        if x[0]==0:seen.append(t)
        e=int(a[0]==0) if t<1 else int(t==1)
        x=step(x,t,e)
        a=periodic(a,t)
    assert [t for t in seen if t>=-3]==[-3]+list(range(0,2*k+1,2))+[2*k+3]
    print('width',6*h,'input up to time',len(bits)-1,''.join(seq),'k',k)

def main():
    z=words(7,True)
    print('width 7; exactly k=8:',z)
    assert not z
    y=words(9,False)
    print('width 9; at least k=8:',y)
    assert y==['001000001','001000002','211120211','211120212']
    for s in ('000001','112111'):
        x=tuple(map(int,s))
        for t in range(-6,2):
            assert (x[-1]==0)==bool(t%2)
            print(t,''.join(map(str,x)))
            if t==0: assert x==(0,1,0,1,0,1)
            x=periodic(x,t)
    for h in list(range(1,17))+[48,100]:
        for d in (0,1,9,30):force(h,d)
    print('forced late-run examples on the free strip: 72 OK')
    for h,bits in enumerate(samples,1):prefix(h,bits)
if __name__=='__main__':main()
