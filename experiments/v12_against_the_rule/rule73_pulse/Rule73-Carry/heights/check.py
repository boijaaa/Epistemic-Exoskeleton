"""Local check of the only positive difference with negative phase still to check."""
from itertools import product
tested = kept = 0
# Starting waits at time -1, for A,B,C,D,R. Free inputs allowed at both ends.
for w in product(range(3), repeat=5):
    if w[1] != 1 or w[2] != 0 or w[3] != 1:
        continue
    for inputs in product((0,1),repeat=6):
        x = w
        tested += 1
        for s in range(3):
            r = (inputs[2*s],) + tuple(u==0 for u in x) + (inputs[2*s+1],)
            x = tuple(u-1 if u else 1+(r[i]^r[i+2]) for i,u in enumerate(x))
        if x[2] == x[3] == 0:
            kept += 1
assert kept == 0 and tested == 576
print(tested, kept)
