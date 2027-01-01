"""Certificate for arbitrary binary radius-one updates on the single seed.
See seed_local.md and selfscale.md. No data files or third-party libraries.
"""
from itertools import product
from selfscale import f,Y,front,induction

def wall():
    # At time t=7h+3 the first mismatch from Y at depths >=2 is at d=3h+5.
    h=4
    d=3*h+5
    t=7*h+3
    x=front(t,0,d+3)
    assert all(x[u]==Y(t,u) for u in range(2,d))
    assert x[d:d+3]==(0,0,1) and Y(t,d)==1
    # In coordinates relative to d, the phase d+10+3t advances by 24.
    for tail in product((0,1), repeat=3):
        w=tuple(Y(t,u)for u in range(d-14,d))+(0,0,1)+tail
        for _ in range(7):
            w=tuple(f(a,b,c)for a,b,c in zip(w[2:],w[1:],w))
        assert w==tuple(Y(t+7,u)for u in range(d,d+3))+(0,0,1)
    print('Wall induction: base h=4, all 8 continuations.')

def coarse(code):
    # Complement colors if necessary so that the observed background starts at 0.
    x=(1,)
    b=0
    out=[]
    for k in range(80):
        out.append((x,b))
        z=(b,b)+x+(b,b)
        x=tuple((code>>(4*a+2*v+c))&1 for a,v,c in zip(z,z[1:],z[2:]))
        b=(code>>(7*b))&1
    return out

def possible(rows):
    if rows[2][1]!=0:return False
    for side in (1,-1):
        seen={}
        # Orient the observed row so the right edge admits depth 1.
        for k,(x,b) in enumerate(rows):
            for D in range(1 if side==1 else 2,k//4):
                bit=x[k+side*(k-D)]
                phase=(D+3*k)%12
                if phase in seen and seen[phase]!=bit:return False
                seen[phase]=bit
    return True

def insert(x,k):
    left=k-4
    right=k+5
    return x[:left]+x[left-12:left]+x[left:right]+x[right:right+12]+x[right:]

def check(rows):
    for k in range(40,52):
        x,b=rows[k]
        assert len(x)==2*k+1
        for s in (-1,1):
            for j in range(4,k-4-12+1):
                assert x[k+s*j]==x[k+s*(j+12)]
    a,b=rows[40]
    assert (insert(a,40),b)==rows[52]

if __name__=='__main__':
    induction()
    wall()
    codes=[]
    for code in range(256):
        rows=coarse(code)
        if possible(rows):
            check(rows)
            codes.append(code)
    print(len(codes),'candidates passed the period-12 extension certificate')
    print(codes)
    assert len(codes)==85
