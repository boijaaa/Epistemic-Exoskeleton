"""Check the sharpness example by a direct exact-cover count using Python integers."""
from pathlib import Path
from itertools import combinations
p='0123456789AB'
lines=Path(__file__).with_name('eight.txt').read_text().splitlines()
T=set(lines.pop())
rows=[r.split() for r in lines]
assert len(rows)==6 and len(T)==8 and T<=set(p)
assert all(len(r)==6 and ''.join(sorted(''.join(r)))==p for r in rows)
groups=[set(b) for r in rows for b in r]
assert all(T&g for g in groups)
assert not any(all(set(t)&g for g in groups) for t in combinations(p,7))
# One choice per group, and one occurrence of every color at each position.
C=[[] for _ in range(36+6*12)]
for i,b in enumerate(groups):
    for color in range(6):
        if '0' in b and i//6!=color: continue
        indices=[i]+[36+6*p.index(x)+color for x in b]
        a=sum(1<<j for j in indices)
        for j in indices:C[j].append(a)
def count(left):
    if not left:return 1
    v=left
    best=None
    while v:
        bit=v&-v
        r=[a for a in C[bit.bit_length()-1] if a&left==a]
        if not r:return 0
        if best is None or len(r)<len(best):best=r
        if len(best)==1:break
        v^=bit
    return sum(count(left^a) for a in best)
assert count((1<<len(C))-1)==1
print('PASS: one normalized naming; minimum transversal 8; witness',''.join(sorted(T)))
