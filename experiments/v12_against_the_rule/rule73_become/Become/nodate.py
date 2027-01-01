from worker import *
from itertools import combinations
def tail(r,start):
    s=at(r,start);seen=set()
    while s not in seen:
        seen.add(s)
        yield s
        s=step(s,r)
if __name__=='__main__':
    a=at(73,16)
    assert a==at(73,20)
    print('16..19:',[code(at(73,i)) for i in range(16,20)])
    for n in [7,10,16]:
        D={pack(a)^pack(s) for r in range(256) if r!=73 for s in tail(r,n)}
        assert 0 not in D
        small=[]
        for d in sorted(D,key=lambda d:(d.bit_count(),d)):
            if not any((d&z)==z for z in small):small.append(d)
        print('lower time limit',n,'8-bit test works',all(d&sum(1<<i for i in positions) for d in small))
        for k in range(1,22):
            def valid(ind):
                m=sum(1<<i for i in ind)
                return all(d&m for d in small)
            x=next((ind for ind in combinations(range(21),k) if valid(ind)),None)
            if x:
                print('min number',k,x,'value',''.join(str(pack(a)>>i&1) for i in x))
                break
