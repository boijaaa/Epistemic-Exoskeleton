"""Rule 73. Shortest determining prefixes for the 134-step wall experiment.
Usage: python3 certify.py rows.txt; two rows I and J, hex, nearest bit at bit zero.
This is a statement about the fixed-wall map on arbitrary and parity-admissible inputs.
It does NOT assert that a perturbed input belongs to the orbit from the seed.
No nonstandard modules are required. Do not use -O.
"""
import sys
from pathlib import Path

WALL = int("10000000101", 2)
STEPS = 134
CONE = 1 + 3 * STEPS


def low(n):
    return (1 << n) - 1


def admissible(x, n):
    # Depth 1,3,... have even bit indices. Only test complete triples.
    # Neighbor at depth 0 is black. An innermost black odd cell can
    # always be extended by choosing its even neighbor black.
    odd_depths = low(2*(n//2))//3
    return (x & odd_depths & ~((x >> 1) & ((x << 1) | 1))) == 0


def step(x):
    # Bit j-1 at depth j. After prepending the wall, depth 1 is at bit 11.
    # A 7-step update moves the new depth 1 to bit 7. Ignore unknown
    # deeper bits by taking only the justified output length at the caller.
    x = (x << 11) | WALL
    for _ in range(7):
        x = ~((x << 1) | x | (x >> 1)) | (x & ((x >> 1) ^ (x << 1)))
    return x >> 7


def trace(x):
    data = []
    for h in range(STEPS+1):
        data.append(x & 1)
        if h < STEPS:
            x = step(x) & low(CONE - 3*(h+1))
    return data


def prove(x, prefix, W, parity=True, details=False):
    """Overapproximate all times. If inconclusive return None, never reject.
    n = number of retained positions in each word (not all identical).
    r = width retained just before stepping, with unknown bits freely added.
    c = number of common leading cells from the wall over all words in S.
    """
    n = prefix
    S = {x & low(n)}
    result = [x & 1]
    peak = 1
    for h in range(1, STEPS+1):
        c = n
        anchor = next(iter(S))
        for v in S:
            d = anchor ^ v
            if d:
                c = min(c, (d & -d).bit_length()-1)
        if c == 0:
            return None
        r = min(c+W, CONE-3*(h-1))
        if r < n:
            S = {v & low(r) for v in S}
            n = r
        out = set()
        mask = low(r-3)
        for v in S:
            for extension in range(1 << (r-n)):
                a = v | (extension << n)
                if not parity or admissible(a,r):
                    out.add(step(a) & mask)
        n, S = r-3, out
        peak = max(peak, len(S))
        assert S
        if details:
            print(h, c, r, n, len(S))
        bits = {a & 1 for a in S}
        if len(bits) > 1:
            return None
        result.append(bits.pop())
    assert result == trace(x)
    return result, peak

if __name__ == '__main__':
    v = [int(line.split()[-1],16) for line in Path(sys.argv[1]).read_text().splitlines()
         if line.strip() and not line.lstrip().startswith('#')]
    assert len(v)==2
    I,J = v
    assert I & low(64) == J & low(64)
    print("first different input depth", ((I^J)&-(I^J)).bit_length())
    assert trace(I)[:-1] == trace(J)[:-1]
    for m,x,k,w,flips,bit in [(417426,I,119,18,[119,125],0),(5501478,J,125,20,[125,126],1)]:
        assert admissible(x,512)
        answer = prove(x,k,w)
        assert answer is not None and answer[0][-1] == bit
        wide = prove(x,k,w,parity=False)
        assert wide is not None and wide[0] == answer[0]
        y = x ^ sum(1<<(j-1) for j in flips)
        assert admissible(y,512)
        assert (x^y)&low(k-1)==0
        assert trace(y)[-1] != bit
        first = next(h for h,(a,b) in enumerate(zip(answer[0],trace(y))) if a!=b)
        assert first == STEPS
        print("sample",m,"minimal prefix",k,"halo",w,"peak (parity,unrestricted)",answer[1],wide[1],
              "end bit",bit,"flip depths",flips,"first change",first)
