"""Rigid partitions, with index 0 as the anchor."""
def length(b,m):
    assert 5 <= m <= 8 and b > m
    return {5:(15*b+1)//2, 6:9*b+1, 7:(21*b+1)//2+1, 8:12*b+2}[m]

def cap(b,m):
    if m % 2:
        return m*cap(b,m-1)//(m-1)
    return m-1+min(2**i+(b-1-i)*(m//2) for i in range(min(b,5)))

def greedy(b,m):
    # Tuples (color, one or two positive indices).
    if m==5:
        ops=[(2,1),(3,2),(4,3),(0,1,2),(1,1,3),(2,2,3)]
        for i in range(4,b):
            if i%2==0:
                ops += [(0,i),(3,i-1,i)]
            else:
                ops += [(1,i),(4,i-3,i),(2,i-1,i)]
    else:
        assert m==8 and b%2 and b>=9
        ops=[(0,1),(1,2),(2,3),(3,4),(4,1,2),(5,1,3),(0,2,3),
             (6,2,4),(1,1,4),(4,3,4)]
        for i in range(5,b):
            if i%2==0:
                ops += [(3,i),(6,i-5,i),(1,i-3,i),(4,i-1,i)]
            else:
                if i<=7:
                    ops += [(7,i),(2,max(i-5,1),i)]
                else:
                    ops += [(2,i),(7,i-5,i)]
                ops += [(5,i-3,i),(0,i-1,i)]
    A=[set() for _ in range(b)]
    out=[[] for _ in range(m)]
    for c,*g in ops:
        assert not set.intersection(*(A[i] for i in g))
        for i in g:
            assert c not in A[i]
            A[i].add(c)
        out[c].append(g)
    if m==8:
        out[7].append([1,3,b-1])
    for row in out:
        row.append(sorted(set(range(b))-set(sum(row,[]))))
    return out

def form(n):
 q=[[{0,2,4},*({i,i+5} for i in range(1,n-5,2)),{n-2},{n-4,n}],
    [{0,2},*({i,i+3} for i in range(1,n-3,2)),{n-2,n}],
    [{0,3,5},*({i,i+5} for i in range(2,n-6,2)),{n-5},{n-3},{1,n-1,n}],
    [{0,n},*({i,i+1} for i in range(1,n-1,2))],
    [{i,i+1} for i in range(0,n,2)],
    [{0,1,3},*({i,i+3} for i in range(2,n-2,2)),{n-1}],
    [{0,*range(1,n-1,2)},*({i} for i in range(2,n-6,2)),{n-3,n-1},{n-5,n}],
    [{0,*range(4,n,2)},*({i} for i in range(1,n-5,2)),{n},{2,n-4,n-2}]]
 return [[sorted(g) for g in L] for L in q]

def rows(b,m):
    if m in (5,8):return list(range(m))
    if b%2:
        return [0,1,4,5,6,7] if m==6 else [0,1,2,3,4,5,7]
    return [0,1,2,3,4,5]+([7] if m==7 else [])

def pattern(b,m):
    P=greedy(b,5) if m==5 else greedy(b,8) if b%2 else form(b-1)
    Q=[P[i] for i in rows(b,m)]
    assert all(sorted(sum(L,[]))==list(range(b)) for L in Q)
    assert sum(map(len,Q))==cap(b,m)==1+2*b*m-length(b,m)
    return Q
