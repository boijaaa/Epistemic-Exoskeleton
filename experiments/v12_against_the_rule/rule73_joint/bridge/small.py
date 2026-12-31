"""Independent small-gap check. No SCC filters. NumPy needed."""
from itertools import product
import numpy as np
from pathlib import Path
def step(x):
    return ((73>>(np.roll(x,1,1)*4+2*x+np.roll(x,-1,1))) & 1)
def test(label,n,per,word):
    a=np.array([[int(x) for x in word]],dtype=np.int16)
    phases=set()
    for _ in range(per):
        b=step(a)
        waits=np.where(a==0,0,np.where(b==0,1,2))[0,::2]
        for u in range(n//2):
            phases.add(tuple(np.roll(waits,u)))
        a=b
    P=np.array(sorted(phases),dtype=np.int16)
    Q=P
    for _ in range(7):
        r=Q==0
        Q=np.where(r,1+(np.roll(r,1,1)^np.roll(r,-1,1)),Q-1)
    Q=np.roll(Q,-2,1)
    inds={tuple(x):i for i,x in enumerate(P)}
    nex=np.array([inds[tuple(x)] for x in Q])
    assert len(set(nex))==len(P)
    stats=[]
    for w in range(5):
        R=3**w
        gap=np.array(list(product(range(3),repeat=w)),dtype=np.int16)
        before=np.repeat(P[:,np.arange(-12,0)%P.shape[1]],R,0)
        x=np.hstack([before,np.tile(gap,(len(P),1)),np.tile([0,0,0,1,1,2,2,0,0,1,1,2],(len(before),1))])
        ok=x[:,12+w-1]!=0
        for _ in range(7):
            r=x==0
            x=np.where(r[:,1:-1],1+(r[:,:-2]^r[:,2:]),x[:,1:-1]-1)
        target=np.repeat(Q[:,np.arange(-6,0)%P.shape[1]],R,0)
        ok &= (x[:,1:7]==target).all(1)
        tail=0
        for a in x[:,7:7+w].T:tail=3*tail+a
        dest=np.where(ok,np.repeat(nex,R)*R+tail,-1)
        longest=0
        while ok.any():
            ok=ok & ok[dest]
            longest+=1
            assert longest<1000,(label,w)
        stats.append(longest)
    return stats
print("id,gap0,gap1,gap2,gap3,gap4")
for i,s in enumerate(Path('../materials/enum.txt').read_text().splitlines(),1):
    n,_,per,_,word=s.split()
    print(i,*test(i,int(n),int(per),word),sep=',')
