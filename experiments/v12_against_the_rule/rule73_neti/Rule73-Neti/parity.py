"""All lengths, unrestricted contexts on both ends, not mirror or single-seed tests."""
from tri import *
def parity(d):
    S,adv=build(d)
    # node label, parity of distance from last 1 (None if absent),
    # set of all possible boundary windows of a 2d-step input.
    Q=[(x,0 if x=='1' else None,S)for x in '012']; seen=set(Q)
    rejected=0
    for x,r,U in Q:
        for y in '012':
            if y==x:continue
            V=adv(U,D[x+y])
            bad=(y=='1' and r==0)
            assert bad==(not V),(d,x,r,y,len(U),len(V))
            if bad:
               rejected+=1; continue
            p=(y,0 if y=='1'else (None if r==None else 1-r),V)
            if p not in seen:seen.add(p);Q.append(p)
    print('depth',2*d,'states',len(Q),'rejected transitions',rejected,flush=True)
if __name__=='__main__':
 prove()
 for d in [2,3,4,5]:parity(d)
