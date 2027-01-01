"""Second check for the obstruction 5 -> 6 -> >=7 by carrying a 10-clock window."""
from itertools import product
def tick(s):
    return ''.join(str(1+((a=='0')^(c=='0'))) if b=='0' else str(int(b)-1)for a,b,c in zip(s,s[1:],s[2:]))
def images(S):
    # Each two-step interior output uses just 3 clocks. Symmetry at the origin.
    return {tick(tick(x[2:0:-1]+x+y+'0')) for x in S for y in '012'}
def level(w):return len(w)-len(w.lstrip('0'))
def returns(S,k):
    for _ in range(k-1): S=images(S)
    assert all(level(w)==1 for w in S)
    seen=set(); big=set()
    while S:
        seen.update(S)
        A=images(S)
        big.update(w for w in A if level(w)>1)
        S=A-seen-big
    return big
A={'00000'+a+''.join(q)for a in '12'for q in product('012',repeat=4)}
B={w for w in returns(A,5) if level(w)==6}
C=returns(B,6)
print('After 5, width-10 prefixes for 6:',sorted(B))
print('Next large levels:',sorted({level(w)for w in C}))
assert len(B)==10 and {level(w)for w in C}=={2,3}
