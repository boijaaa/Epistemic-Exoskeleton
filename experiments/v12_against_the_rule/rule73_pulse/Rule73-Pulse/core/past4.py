"""B prefix predecessor. Free input at s-5. Closed finite graph, unbounded lengths."""
from functools import lru_cache
if not __debug__:raise RuntimeError
B = (2,1,1,1,2,0)
P = [tuple(map(int,x)) for x in ('010010100100','100100010010')]
@lru_cache(None)
def edges(state,pos):
    result=[]
    for x in range(3):
        nxt=list(state);first=last=None
        for j,(left,pending) in enumerate(state):
            nxt[j]=(left if pending is None else pending==0, x)
            if pending is None:break
            x=pending-1 if pending else 1+(left != (x==0))
            if j==0:first=x
            if j==4:last=x
        if last is None or last==B[(pos-5)%6]:
            result.append((tuple(nxt),(pos+1)%12,first))
    return result

init=(tuple((j%2==1,None) for j in range(5)),0,(0,1))
todo=[init];seen={init};bad=set()
for a,u,options in todo:
    for b,v,w in edges(a,u):
        ok=tuple(i for i in options if w is None or P[i][(u-1)%12]==w)
        if not ok:
            bad.add((b,v))
        elif (b,v,ok) not in seen:
            seen.add((b,v,ok));todo.append((b,v,ok))
print('valid states',len(seen))
for k in range(6):
    print(k,len(bad))
    assert bool(bad)==(k<5)
    bad={(b,v) for a,u in bad for b,v,w in edges(a,u)}
