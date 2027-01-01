"""Exhaustive transients and first cycles. No time supplied to the decoder."""
from worker import initial,step,at,pack,code
from itertools import combinations
coordinates=(0,1,2,6,14)
def read(state,ind=coordinates):
    return ''.join(str((pack(state)>>i)&1) for i in ind)
def states(r):
    s=initial
    path=[]
    first={}
    while s not in first:
        first[s]=len(path)
        path.append(s)
        s=step(s,r)
    return path,first[s]
def decode(data):
    return [r for r in range(256) if any(read(s)==data for s in states(r)[0])]
if __name__=='__main__':
    total=0
    out=set()
    for r in range(256):
        path,a=states(r)
        total+=len(path)
        if r!=73:
            out.update(map(pack,path))
            assert not any(read(u)=='01001' for u in path)
            continue
        assert (a,len(path)-a)==(16,4)
        assert all((read(s)=='01001')==(t>=8 and t%4==0) for t,s in enumerate(path))
        print('target cycle starts',a,'period',len(path)-a)
        print('target matches before first repeat',[i for i,s in enumerate(path) if read(s)=='01001'])
        print('cycle 8-bit codes',[code(s) for s in path[a:]])
    assert decode('01001')==[73]
    print('states counted per rule then summed',total,'unique decoder output',decode('01001'))
    # To give a single fixed response at every multiple of 4 >= 8,
    # the selected bits must agree across 8,12,16. Test smaller subsets.
    a,b,c=[pack(at(73,h)) for h in (8,12,16)]
    stable=[i for i in range(21) if not (((a^b)|(b^c))>>i)&1]
    for n in range(5):
        for ids in combinations(stable,n):
            m=sum(1<<i for i in ids)
            assert any(((u^a)&m)==0 for u in out)
    print('no constant certificate of length <=4 among these 21 positions')
