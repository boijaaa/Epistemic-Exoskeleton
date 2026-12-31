"""Exact phase inherited by every consecutive pair of diagonal contacts."""
from itertools import product

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

def step(w, left, right):
    f = (left,) + tuple(c == 0 for c in w) + (right,)
    return tuple(c-1 if c else 1+(f[i]^f[i+2]) for i,c in enumerate(w))

def successors(w):
    W = {(0,)+w}
    for l in (1,0,0):
        W = {step(s,l,r) for s in W for r in (0,1)}
    return {s[:-1] for s in W}

def digits(w):
    return ''.join(map(str,w))

def phase():
    V = list(product(range(3),repeat=7))
    D = {w:successors(w) for w in V}
    N = {w:set() for w in V}
    for w,A in D.items():
        for v in A:
            N[w].add((v,1))
            N[v].add((w,-1))
    z = tuple(map(int,'0010211'))
    Q = [z]
    H = {z:0}
    for w in Q:
        for v,d in sorted(N[w]):
            h = (H[w]+d)%8
            if v not in H:
                H[v] = h
                Q.append(v)
            assert H[v] == h
    assert len(H) == len(V)
    assert all(H[v] == (H[w]+1)%8 for w in D for v in D[w])
    for i,s in enumerate('001021 220022 022002 102200 002120 220101 021201 101022'.split()):
        u = tuple(map(int,s))
        assert {H[u+(c,)] for c in range(3)}=={i}
        print(s,{H[u+(c,)] for c in range(3)})
    print('words',len(V),'edges',sum(map(len,D.values())))
    for k,n in [(2,1),(4,2),(8,7)]:
        assert len({(w[:n],h%k) for w,h in H.items()}) == 3**n
        print('mod',k,'width',n)
    print('counts',[list(H.values()).count(i) for i in range(8)])
    return H

if __name__ == '__main__':
    phase()
