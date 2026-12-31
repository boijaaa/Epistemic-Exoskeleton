"""Certified first realignment and next nonshort gap by the transmitted phase."""
from incoming.phase import phase,successors,step,digits
P=phase()
early=(7,3,5,3,7,3,5,3)
jump=(5,0,3,0,5,0,3,0)
gaps=(5,8,5,6,9,8,5,6)
labels=['0010','2200','0220','1022','0021','2201','0212','1010']
phi4=[0,2,2,3,1,3,1,1,1]
for w,p in P.items():
    assert p%4==phi4[3*w[0]+w[1]]

def first(w):
    Z={(0,)+w}
    hits=set()
    for j in range(6):
        K={x for x in Z if (x[0]+j+1)%2==0}
        if K:hits.add(j+2)
        Z={step(x,1-j%2,r) for x in Z-K for r in range(2)}
    assert not Z
    return hits

def next_large(w):
    z={((0,)+w,0)}
    found=set()
    for j in range(16):
        fresh=set()
        for s,t in z:
            if s[:2]==(0,0):
                if j+3-t>3:
                    found.add((t,j+3-t))
                    continue
                t=j+3
            for r in (0,1):fresh.add((step(s,1-j%2,r),t))
        z=fresh
        if not z:break
    assert not z
    return found

X=set(P)
for j in range(1,21):
    V=set.union(*map(successors,X))
    assert V<=X
    X=V
    if j==8:
        for w in X:
            assert first(w)=={early[P[w]]}
            if P[w]%2:
                assert next_large(w)<={(0,6),(0,8),(0,10)}
        print('eight transfers',len(X),'delays',early)
    if j==16:
        for w in X:
            p=P[w]
            assert next_large(w)=={(jump[p],gaps[p])}
        print('sixteen transfers',len(X),'next',list(zip(jump,gaps)))
    if j==20:
        assert all(digits(w[:4])==labels[P[w]] for w in X)
        print('twenty transfers',len(X),'agrees with four-clock code')

