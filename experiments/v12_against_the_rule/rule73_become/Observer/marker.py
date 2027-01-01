"""Check wall phase, overlap lengths, and the packing in wall.cpp."""
from selfscale import Y,front, f
from seed_local import wall
import sys
def step(u): return tuple(f(a,b,c) for a,b,c in zip(u,u[1:],u[2:]))
def packed(x,h):
    z=(x<<17)|0b10000000101011100
    for _ in range(h):
        z=~(z|(z>>1)|(z>>2))|((z>>1)&(z^(z>>2)))
    return (z>>(17-2*h))&((1<<111)-1)
def checks():
    wall()
    m=4
    t=7*m+3
    a=4*m-4
    w=tuple(map(int,'10000000101011100'))
    assert tuple(front(t,0,t+1)[t-a-i] for i in range(17))==w
    for h,g in enumerate([2,2,2,1,1,1,0]):
        def y(r):return Y(t+h,t-a-r)
        errors=[r for r,c in enumerate(w)if c!=y(r)]
        assert max(errors)==g
        assert all(y(r)==int('111010100000'[(50+3*h-r)%12])for r in range(60))
        def b(j):return y(g+j)^(j==0)
        out=[]
        for l in range(4,28,2):
            j=next(i for i in range(l,l+13) if b(i)!=b(i-l))
            out.append(g+j)
        print('phase',h,'mismatch offsets',errors,'L for 4,6,...,26',out)
        w=step(w)
def independent(path):
    with open(path,'rb') as inp:
        for m in range(81):
            row=int.from_bytes(inp.read(64),'little')
            if m<4:continue
            for h in range(7):
                t=7*m+3+h
                a=4*m-4+h
                origin=t-a
                x=front(t,0,origin+112)
                assert packed(row,h)==sum(x[origin+i+1]<<i for i in range(111))
    print('111-bit phase windows agree with direct seed at m=4..80, all phases')
if __name__=='__main__':
    checks()
    if len(sys.argv)>1:independent(sys.argv[1])
