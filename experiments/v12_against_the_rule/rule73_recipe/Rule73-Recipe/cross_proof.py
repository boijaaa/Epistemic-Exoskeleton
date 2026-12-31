"""Finite certificates for Rule 73 pulses crossing the central edge.
All times printed are relative to the common clock-0/clock-1 firing.
No assumption about how often the premises occur.
"""
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def tick(w,l,r):
    """Update a strip of clocks with left/right outside firing bits l,r."""
    fire=(l,)+tuple(a==0 for a in w)+(r,)
    return tuple(a-1 if a else 1+(fire[i]^fire[i+2]) for i,a in enumerate(w))

def central(w,r):
    """The leftmost clock in w is clock 0 and always alternates."""
    return (1-w[0],)+tick(w[1:],w[0]==0,r)

def advance(S):
    return {central(w,r) for w in S for r in (0,1)}

def joint(w,i):
    return w[i:i+2]==(0,0)

def force(steps):
    """Clock prefix forced by outward steps. Start with J0."""
    w=(0,0)
    for i in range(steps):
        # Clock i+1 fires at times 3i and 3i+3, hence waits 0,2,1,0.
        # Update clocks 0..i with that boundary, then append J_(i+1).
        w=w[:-1]
        for r in (1,0,0):
            w=central(w,r)
        w=w+(0,0)
    return w

def forward(n):
    v=force(n)
    S={v}
    print('outward',n,'forced at',3*n,''.join(map(str,v)))
    for s in range(3*n,64):
        if s==34:
            assert all(not joint(w,6) for w in S)
            print("no inward 6 at 34")
        if s==52:
            assert all(w[:3]==(0,0,0) for w in S)
            print("no outward step immediately at 52")
        if s==63 and n>=12:
            assert not any(joint(w,3) for w in S)
            print("no outward 3 at 63")
        if s in (37,40,43,46,49,52):
            j=(52-s)//3
            assert all(joint(w,j) for w in S)
            print('inward',j,s,len(S))
        if s in (54,57,60):
            j=(s-54)//3
            if j<=n-9: assert all(joint(w,j) for w in S)
            if all(joint(w,j) for w in S):
                print('outward again',j,s,len(S))
            else:
                print('not forced in the relaxed test',j,s)
                break
        S=advance(S)

def incoming(w):
    # At edge i the pair is 00. Clock i fires now and in three steps,
    # so its firing bits at the first three times are 1,0,0.
    S={(0,)+w}
    for l in (1,0,0):
        S={tick(a,l,r) for a in S for r in (0,1)}
    # Keep clocks i+1 through i+9 as the next 9-clock window.
    return {v[:-1] for v in S}

def reverse():
    # At edge i preserve clocks i+2 through i+10. Allow any 9-clock window.
    S=set(product(range(3),repeat=9))
    for h in range(1,36):
        Q={v for w in S for v in incoming(w)}
        assert Q<=S
        S=Q
        if h not in (26,27,34,35): continue
        # T is an odd time, with c0=c1=0, and no extra future assumptions.
        live={(0,0)+w for w in S}
        counts=[len(live)]
        for j in range(1,5):
            for _ in range(3):
                live=advance(live)
            live={w for w in live if joint(w,j)}
            counts.append(len(live))
        print("inward",h,"surviving configurations at outward steps 0..4",counts)
        if h>=27: assert counts[4]==0
        if h>=35: assert counts[3]==0

if __name__=='__main__':
    forward(9)
    forward(10)
    forward(11)
    forward(12)
    reverse()
