"""Independent array computation of the 13-clock base. Requires NumPy."""
import numpy as np
L=13
P=3**np.arange(L-1,-1,-1)
states=np.arange(3**L)
w=((states[:,None]//P)%3).astype(np.int8)
f=w==0
right=np.zeros_like(f)
right[:,:-1]=f[:,1:]
left=np.zeros_like(f)
left[:,1:]=f[:,:-1]
succ=[]
for p in (0,1):
    left[:,0]=p
    a=[]
    for ext in (0,1):
        right[:,-1]=ext
        a.append((np.where(f,1+(left^right),w-1)@P).astype(np.int32))
    succ.append(a)
for k in [8,17]:
    ok=np.ones(len(states),dtype=bool)
    path={}
    for t in range(2*k,-7,-1):
        a,b=succ[t%2]
        ok=ok[a]|ok[b]
        if t==-3 or (t>=0 and t%2==0):
            ok &= f[:,0]
            if t==-3 or (t==16 and k==8):
                ok &= (f[:,1]!=bool(t%2))
            elif t<2*k:
                ok &= (f[:,1]==bool(t%2))
        if t<=0:path[t]=ok.copy()
    print('k',k,'at -6',ok.sum())
    if k==8:
        assert not np.any(ok)
        continue
    assert ok.sum()==5
    y=np.flatnonzero(ok)
    for t in range(-6,1):
        a,b=succ[t%2]
        y=y[path[t][y]]
        print(t,len(y),*[''.join(map(str,x)) for x in w[y]])
        assert (f[y,5]==bool(t%2)).all()
        if t==-3:assert np.all(f[y,6] & (f[y,5]!=f[y,7]))
        if t==0:assert (w[y,:7]==np.arange(7)%2).all()
        if t==-5:
            assert set(''.join(map(str,x)) for x in w[y])=={'0010000010000','2111202111202'}
        y=np.unique(np.r_[a[y],b[y]])
print('OK')
