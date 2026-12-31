"""Direct finite checks with clock tuples, independent of C++ bit encoding."""
from itertools import product
from pathlib import Path
wall=(0,0,0,1,1,2,2,0,0,1,1,2)
def step(x):
    return tuple(w-1 if w else 1+((x[i-1]==0)^(x[i+1]==0)) for i,w in enumerate(x[1:-1],1))
def succ(w):
    n=len(w)
    out=set()
    for a,b in product(range(3),repeat=2):
        x=(0,0,0,a,b)+w[::-1]+wall
        for k in range(7):x=step(x)
        out.add(x[:n][::-1])
    return out
def words(k,w=''):
    if len(w)>=k:
        if len(w)==k and all(w>w[i:]+w[:i] for i in range(1,k)):yield w
    else:
        yield from words(k,w+'21')
        yield from words(k,w+'211')
if __name__=='__main__':
    assert list(w for k in range(2,17) for w in words(k))==Path(__file__).with_name('words.txt').read_text().split()
    g={w:succ(w) for w in product((1,2),range(3))}
    for w in sorted(g):print(w,'->',sorted(g[w]))
