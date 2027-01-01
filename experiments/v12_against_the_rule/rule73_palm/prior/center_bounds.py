"""Local certificates for the single-seed Rule 73 clock system. Python 3.10+."""
from itertools import product

def successors(s):
    choices=[]
    for i,x in enumerate(s):
        if x: choices.append((x-1,))
        elif i in (0,len(s)-1): choices.append((1,2))
        else: choices.append((1+int((s[i-1]==0) ^ (s[i+1]==0)),))
    yield from product(*choices)

def check(d,a,b,C):
    states = list(product(range(3), repeat=d+2))
    edges = []
    for s in states:
        for t in successors(s):
            short = [int(x == 0 and y == 1) for x,y in zip(s,t)]
            edges.append((s,t,short[0]-a*short[d]-b*short[d+1]))
    phi = dict.fromkeys(states,0)
    for _ in range(len(states)):
        changed=False
        for s,t,w in edges:
            if phi[t] < phi[s]+w:
                phi[t]=phi[s]+w
                changed=True
        if not changed: break
    assert min(phi.values())>=0 and max(phi.values())<=C
    assert all(phi[t]-phi[s]>=w for s,t,w in edges)
    print(d,a,b,C,len(states),len(edges),max(phi.values()))
    if d==2: print("potential, lexicographic order", ''.join(map(str,phi.values())))

def local_period2():
    # Check the forcing implication on a five-step alternating window.
    paths=[(s,) for s in product(range(3),repeat=3)]
    for _ in range(4):
        paths=[p+(t,) for p in paths for t in successors(p[-1])]
    for p in paths:
        F=[[int(x==0) for x in s] for s in p]
        if all(F[t][j]!=F[t+1][j] for t in range(4) for j in (0,1)):
            assert F[1][0]==F[1][2]
    print('two-step propagation', len(paths))

def last_mask():
    # Two clock systems. Columns 0,1 agree at u,...,u+4.
    # Column 2 differs at u+2, agrees at u+3,u+4,u+5.
    paths=[(s,) for s in product(range(3),repeat=3)]
    for _ in range(5):
        paths=[p+(t,) for p in paths for t in successors(p[-1])]
    seen={}
    for p in paths:
        F=tuple(tuple(int(x==0) for x in s) for s in p)
        key=tuple(r[:2] for r in F[:5]),tuple(r[2] for r in F[3:])
        seen.setdefault(key,[set(),set()])[F[2][2]].add(F)
    total=0
    for a,b in seen.values():
        if not a or not b: continue
        for f in a|b:
            assert f[0]==(1,1,0) and f[3][1] and f[4][2]
            assert f[1][2]+f[2][2]==1
            total+=1
    assert total
    print('mask patterns',total)

if __name__=='__main__':
    if not __debug__: raise ValueError('Do not use python -O')
    check(1,2,2,4)
    check(2,2,2,6)
    check(5,7,6,18)
    check(6,7,6,26)
    local_period2()
    last_mask()
