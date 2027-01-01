"""An all-time bound for strictly increasing large central collisions.
No sample data required. Use python3 without -O.
A clock with value 0 today is white at its even cell. Odd times have c0=0.
"""
from itertools import product
from collections import Counter
def F(a,b,c):
    return str(0 if b=='2' else int(b)+((a==b)^(c==b)))
def advance(x):
    assert x[0]=='0'
    return '0'+''.join(F(a,b,c) for a,b,c in zip(x,x[1:],x[2:]))
def D(w):
    assert w[0]!='0'
    return advance('00'+w)[1:]
def L(s):
    return len(s)-len(s.lstrip('0'))
def tails(m):
    return {a+''.join(b)for a in '12'for b in product('012',repeat=m-1)}
def drift(U,k):
    for _ in range(k):
        U={D(w) for w in U}
    return U
def next_large(w):
    # At the last odd time before the next small collision, the word is 0w.
    assert w[0]=='1'
    s=advance('0'+w)
    assert L(s)==1
    for j in (1,2,3):
        s=advance(s)
        if L(s)>=2:
            return j,s
    raise AssertionError('insufficient horizon')
def outcome(w):
    j,s=next_large(w)
    assert L(s)<len(s)
    return j,L(s)
if __name__=='__main__':
    # Long fronts. After k-1 drifts, k>=7 gives a subset of D^6(S).
    S=tails(6)
    print('D^0',len(S))
    for n in range(1,7):
        T=drift(S,1)
        assert T<=S
        S=T
        print('D^'+str(n),len(S))
    assert {outcome(w)for w in S}=={(1,3),(3,2)}
    print('k >= 7',sorted((w,outcome(w))for w in S))
    # When k=5, inspect the next big birth. If it has k=6 its following letter must be 1.
    S=drift(tails(10),4)
    stats=Counter()
    for w in S:
        j,s=next_large(w)
        assert len(s)>=7
        stats[j,s[:7]]+=1
        if L(s)==6:assert s[6]=='1'
    assert any(u=='0000001'for j,u in stats)
    print('k=5',len(S),'histogram of (number of small collisions, first seven clocks)')
    print(sorted(stats.items()))
    S=drift({x for x in tails(6) if x[0]=='1'},5)
    ans={outcome(w)for w in S}
    print('k=6 after k=5, possibilities',sorted(ans))
    assert ans<={(1,3),(3,2)}
    print('No 5 -> 6 -> k>=7, and every k>=7 resets. Maximum length <= 5.')
