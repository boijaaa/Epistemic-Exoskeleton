"""Rule 73 on clocks. Check four-step preimages by an uncompressed finite graph."""
from itertools import product
from collections import defaultdict

A = "001000"
B = "211120"
M = "001111111001"
N = "100010010100"

def local(a,b,c):
    return str(int(b)-1 if b!='0' else 1+((a=='0')^(c=='0')))

def shrink(x):
    return ''.join(local(*z) for z in zip(x,x[1:],x[2:]))

def advance(x,n=1):
    for _ in range(n):
        x=shrink(x[-1]+x+x[0])
    return x

def shift(x,i):
    return x[i:]+x[:i]

def graph():
    # An edge at phase j consists of 9 successive input letters.
    # Read the middle clock after 1 step, and require its 4-step value.
    edges=[]
    for chars in product("012", repeat=9):
        x=''.join(chars)
        y=shrink(x)
        out=shrink(shrink(shrink(y)))
        for j,l in enumerate(A):
            if l==out:
                edges.append(((j,x[:-1]),(j+1 if j<5 else 0,x[1:]),y[3]))
    print("initial",len(edges))
    for r in range(500):
        left={u for u,_,_ in edges}
        right={v for _,v,_ in edges}
        e=[(u,v,y) for u,v,y in edges if u in right and v in left]
        if len(e)==len(edges): break
        edges=e
    else: raise AssertionError("no fixed point")
    print("stripped",r,len(edges))
    g=defaultdict(set)
    for u,v,y in edges:
        g[u].add((v,y))
    # Every possible output word along a path of length 18 starting at phase 0.
    frontier={(u,"") for u in g if u[0]==0}
    for _ in range(18):
        frontier={(v,s+y) for u,s in frontier for v,y in g[u]}
    found=sorted({s for _,s in frontier})
    print("18 letters",found)
    expected=sorted((w*2)[j:j+18] for w in (M,N) for j in (0,6))
    assert found==expected
    assert len({s[:12] for s in found})==4
    assert all(s[:6]!=s[6:12] for s in found)
    return r

def count():
    for w in M,N:
        assert advance(w,3)==A*2
        print(w)
        for i in range(12):
            v=shift(w,i)
            if v[0]!='0' or v[-1]!='0': continue
            # Adjacent output zeroes force both input letters to 1.
            # Cut between them, then test each length-12 block independently.
            opts={'0':'1','1':'02','2':'0'}
            blocks=[''.join(t) for t in product(*(opts[z] for z in v))]
            good=[x for x in blocks if advance(x)==v]
            print(i,v,len(good),good[0])
            assert len(good)==(68 if w==M else 16)
            break

if __name__=="__main__":
    graph()
    count()
    assert advance("002001",3)==A
    assert advance("001002",4)==B
    print("verified")
