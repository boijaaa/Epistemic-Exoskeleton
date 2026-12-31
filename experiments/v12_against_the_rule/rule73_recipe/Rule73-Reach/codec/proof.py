"""Exact local inverse for X(3) -> X(5), including its question complexity."""
from functools import lru_cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("Please keep assertions enabled.")


def step(a):
    return (1-a[0],)+tuple(c-1 if c else 1+((a[i-1]==0)!=(a[i+1]==0))
                           for i,c in enumerate(a[1:-1],1))


def p(a):
    return str(int(a[1]==a[2]==0))


def output(a):
    return (a[1],a[2],int(a[2]==a[3]==0))


def graph():
    G={}
    q=[(1,0,0,0)]
    for a in q:
        if a in G:
            continue
        G[a]={step(a+(z,)) for z in (0,1)}
        q.extend(G[a])
    return G


def table(G):
    K={}
    for a in G:
        Q={(a,'',None)}
        for j in range(-4,5):
            Q={(b,r+p(u),(u[0],output(u)) if j==0 else c)
               for u,r,c in Q for b in G[u]}
        for _,r,(i,c) in Q:
            assert K.setdefault((i,r),c)==c
    return K


@lru_cache(None)
def cost(V):
    if len({c for r,c in V})==1:
        return 0
    return min(1+max(cost(tuple((r,c) for r,c in V if r[j]==k)) for k in "01")
               for j in range(9) if len({r[j] for r,c in V})==2)


def fixed(V):
    for j in range(10):
        masks=[]
        for I in combinations(range(9),j):
            H={}
            if all(H.setdefault(''.join(r[k] for k in I),c)==c for r,c in V):
                masks.append(I)
        if masks:
            return masks


def verify():
    G=graph()
    K=table(G)
    print("vertices",len(G),"edges",sum(map(len,G.values())),"keys",len(K))
    assert len(G)==38 and len(K)==47
    A=[]
    u=(1,)+(0,)*275
    for _ in range(262):
        A.append(u)
        u=step(u)
    R=''.join(map(p,A))
    M={}
    for t in range(5,259):
        key=(A[t-1][0],R[t-5:t+4])
        assert key[0]==t%2
        M.setdefault(key,t)
        assert output(A[t-1])==K[key]
    assert M.keys()==K.keys()
    print("all keys at central time <=",max(M.values()),"latest observation",max(M.values())+4)
    for i in (0,1):
        V=tuple((r,c) for (b,r),c in sorted(K.items()) if i==b)
        print("parity",i,"keys",len(V),"fixed",fixed(V),"adaptive",cost(V))
        assert (len(fixed(V)[0]),cost(V))==[(8,6),(9,5)][i]
    print("parity X3-window c1 c2 X5 t")
    for (i,r),c in sorted(K.items()):
        print(i,r,*c,M[i,r])


if __name__=="__main__":
    verify()
