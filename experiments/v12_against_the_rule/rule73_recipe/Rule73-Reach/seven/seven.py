"""Seven-clock splice: exact finite certificate and an independent worked example."""
from itertools import product

if not __debug__:
    raise RuntimeError("Please keep assertions enabled.")


def triples(m):
    return [(a, b, m-a-b) for a in range(m+1) for b in range(m-a+1)]


def successors(v):
    a, b, c = v
    return [(b, a+c-j, j) for j in range(a+1)]


def winning(m):
    S = set(triples(m))
    while True:
        U = {v for v in S if {w[2]%2 for w in successors(v) if w in S} == {0, 1}}
        if U == S:
            return S
        S = U


def paths(v, word):
    R = {v: [v]}
    for d in word:
        R = {w: path+[w] for u, path in R.items() for w in successors(u) if w[2]%2 == d}
    return R


def certificate():
    for m in range(1, 6):
        print("controllers", m, "winning", sorted(winning(m)))
    S = winning(5)
    assert len(S) == 8 and all(not winning(m) for m in range(1, 5))
    for n in range(5):
        feasible = good = 0
        for v in triples(5):
            for word in product((0, 1), repeat=n):
                reach = set(paths(v, word))
                feasible += bool(reach)
                good += bool(reach & S)
        print("prefix", n, "feasible", feasible, "end in winning set", good)
        assert (good == feasible) == (n == 4)


def ordinary(a):
    return [1-a[0]] + [v-1 if v else 1+((a[i-1]==0) != (a[i+1]==0))
                        for i, v in enumerate(a[1:-1], 1)]


def group(row):
    return tuple(row.count(i) for i in range(3))


def controller_step(row, w):
    j = w[2]
    nxt = []
    for v in row:
        if v:
            nxt.append(v-1)
        elif j:
            nxt.append(2)
            j -= 1
        else:
            nxt.append(1)
    assert not j and group(nxt) == w
    return nxt


def J(row, i):
    return int(row[i] == row[i+1] == 0)


def demonstrate(K=12, T=180, end=1200):
    # Use the true orbit to initialize through T. Every step drops one unused cell.
    true = [[1]+[0]*(2*end+30)]
    for t in range(end):
        true.append(ordinary(true[-1]))
    R = K+6
    mid = slice(K+1, R)
    S = winning(5)
    prefix = [true[t+1][mid].count(2)%2 for t in range(T, T+4)]
    opts = paths(group(true[T][mid]), prefix)
    path = opts[min(opts.keys() & S)]
    a = true[T][:]
    errors, last = set(), None
    longest = 0
    for t in range(T, end):
        assert a[R:] == true[t][R:]
        if t >= T+9:
            assert a[K] == t%2
            if J(a, 1):
                if last is not None:
                    longest = max(longest, t-last)
                last = t
        x = ordinary(a)
        b = x[:K] + true[t+1][K:]
        if t < T+4:
            w = path[t-T+1]
        else:
            b[K] = a[K]-1 if a[K] else 1+(t%2)
            d = (J(a, K-1)+J(a, R)+(b[K]==2)+(b[R]==2))%2
            w = min(v for v in successors(group(a[mid])) if v in S and v[2]%2==d)
        b[mid] = controller_step(a[mid], w)
        assert all((u-1==v if u else v in (1, 2)) for u, v in zip(a,b))
        wrong = {i for i, (u,v) in enumerate(zip(b,x)) if u != v}
        assert all(K<=i<=R for i in wrong)
        assert len(wrong)%2==0
        errors |= wrong
        assert (sum(a[K:R+1])+sum(b[K:R+1])+7+J(a,K-1)+J(a,R))%2==0
        a = b
    assert longest <= 4*K+1 and last is not None and end-last<=4*K+1
    print("example", "K", K, "T", T, "end", end, "defect sites", sorted(errors),
          "maximum complete gap after lock", longest)


if __name__ == "__main__":
    certificate()
    demonstrate()
