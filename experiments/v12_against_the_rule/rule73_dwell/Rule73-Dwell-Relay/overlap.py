"""Conditional period bounds for recurring pairs in the order of forks.csv.

A target has 33 markers. For two selected starts in a periodic tail in
cyclic order, a gap < 33 markers requires an exact suffix/prefix overlap.
The bound for longer gaps charges 33 whole markers at least. The optional
extra exclusion follows from finite_powers.cpp, valid for arbitrary phases.
"""
from itertools import permutations
V = [
  ("121 121 473 341 121 122 122 122 121 321", "631", "222"),
  ("121 153 123 121 121 151 221 157 346 321", "253", "643"),
  ("121 321 121 221 221 321 121 221 221 221", "221", "353"),
  ("321 121 151 221 124 443 122 421 234 131", "124", "121"),
]
def scalar(t):
    return tuple(int(x)-(i%3==1) for i,x in enumerate(t.replace(" ","")))
words = [scalar(w+x) for w,a,b in V for x in (a,b)]
def gap(i,j,measure,use_powers):
    w,z=words[i],words[j]
    step=3 if measure=="T" else 1
    n=next(k for k in range(step,34,step) if w[k:]==z[:-k])
    if use_powers and i==5 and j in (4,5):
        # A repeat of the 30-marker prefix starting at offset 33 is
        # impossible. It forces 213+177 samples, exceeding 365.
        assert n==33
        n+=step
    if measure=="y":
        return sum(2+3*x for x in w[:n])+5*max(0,n-33)
    return n//step
def report(measure,extra):
    D=[[gap(i,j,measure,extra) for j in range(8)] for i in range(8)]
    pair=[D[i][i+1]+D[i+1][i] for i in range(0,8,2)]
    entire=min(sum(D[i][j] for i,j in zip((0,)+p,p+(0,)))
               for p in permutations(range(1,8)))
    print(measure, "finite_powers",extra, "pairs",pair, "all",entire)
if __name__=="__main__":
    for mode in (False,True):
        for unit in ("T","r","y"):
            report(unit, mode)
