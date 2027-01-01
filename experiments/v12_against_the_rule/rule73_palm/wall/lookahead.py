"""Integer certificate for the 43^q finite wall extension test.
Use Python 3.10+ with helix.py in the same directory. No third-party packages.
This is a depth bound, not a test of arbitrary periods in one finite run.
"""
from collections import defaultdict
from helix import words, check_wall, solve

def graph(n):
    # a,b,c are 13-bit words of three consecutive clocks. The current
    # temporal segment is b[6:6+n]. c starts n steps later than b.
    W = words(13)
    h = 6+n
    # Index possible successor pairs (b,c) by the right-hand coincidence
    # mask b AND (u+c)[:h].  The unknown n-bit prefix u precedes c.
    right = defaultdict(set)
    for c in W:
        for u in words(n):
            w = u+c
            if '11' not in w and '000' not in w:
                right[int(w[:h],2)].add(c)
    table = {}
    for b in W:
        table[b] = defaultdict(set)
        for r,cs in right.items():
            table[b][int(b[:h],2)&r].update((b,c) for c in cs)

    edges = defaultdict(dict)
    for a in W:
        for b in W:
            # At each firing of b the two neighbors differ iff no firing
            # occurs two ticks later. The AND keeps the low h bits only.
            key = int(b[:h],2) & (int(a[7-n:],2) ^ ~int(b[2:2+h],2))
            if key in table[b]:
                label = b[6:6+n], key & ((1<<n)-1)
                edges[a,b][label] = table[b][key]
    return edges

def matrix():
    G = [graph(3),graph(4)]
    # Nonempty subsets reachable from all sources in the n=3 phase.
    root = 0,frozenset(G[0])
    states = [root]
    seen = {root}
    succ = {}
    for state in states:
        phase,vertices = state
        targets = defaultdict(set)
        for v in vertices:
            for label,dst in G[phase][v].items():
                targets[label].update(dst)
        succ[state] = []
        for dst in targets.values():
            t = 1-phase,frozenset(dst)
            succ[state].append(t)  # parallel edges for different labels
            if t not in seen:
                states.append(t)
                seen.add(t)
    P = [s for s in states if s[0]==0]
    rank = {s:i for i,s in enumerate(P)}
    M = [[rank[t] for r in succ[s] for t in succ[r]] for s in P]
    counts = len(states),len(M),sum(map(len,M))
    print('DFA vertices, M dimension, M entry sum', *counts)
    assert counts == (669,396,17239)
    return M

def certify():
    check_wall()
    assert solve(1,False)==solve(1)==30
    M = matrix()
    d = len(M)
    def mul(v):
        return [sum(map(v.__getitem__,row)) for row in M]
    w = mul(mul([1]*d))
    assert min(w)>0 and all(a<=43*b for a,b in zip(mul(w),w))
    print('w range',min(w),max(w))
    trace = [0]*5
    C = 0
    for i in range(d):
        v = [int(i==j) for j in range(d)]
        for j in range(1,5):
            v = mul(v)
            trace[j] += v[i]
        C += max((a*w[i]+b-1)//b for a,b in zip(v,w))
    print('traces q=1..4',*trace[1:])
    print('C',C)
    assert trace[1:]==[45,1789,77856,3303585] and C==3332000
    assert all(trace[q]+7<=43**q for q in (2,3))
    assert C+7<=43**4
    print('verified: decision depth at most 43**q for every positive q')

if __name__=='__main__':
    certify()
