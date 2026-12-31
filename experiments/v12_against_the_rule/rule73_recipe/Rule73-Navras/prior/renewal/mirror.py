"""Rule 73. Only the initial row changes. All times are zero based."""
import sys
import struct
from itertools import pairwise

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def bit(z, i):
    return z >> i & 1


def update(z, n):
    """Parallel update of n bits, rotating only at the two boundaries."""
    mask = (1 << n) - 1
    l = ((z << 1) | (z >> (n-1))) & mask
    r = (z >> 1) | ((z & 1) << (n-1))
    return (~(l | z | r) | (z & (l ^ r))) & mask


def reflected(half, D):
    """Copy sites 0 through D, then reflect at both endpoints."""
    assert half >> (D+1) == 0
    return half | sum(bit(half, i) << (2*D-i) for i in range(1, D))


def clocks(z, w, d):
    return ''.join('0' if not bit(z, 2*i) else '2' if bit(w, 2*i) else '1'
                   for i in range(1, d+1))


def length(w, t):
    # w is the row at time t+1. Reach, section 1.
    return next(i-1 for i in range(1,60) if bit(w, 2*i) != ((t+i) & 1))


def family(d):
    r = (d-1) % 6 + 1
    B = r <= 3
    D = 2*d + 1 + (r in (1,4))
    pattern = '000001' if B else '110111'
    half = 1 + sum(int(pattern[(i-1)%6]) << (2*i) for i in range(1, d+1))
    if D % 2 == 0:
        half |= ((d+1)%2) << D
    row = [reflected(half, D)]
    for _ in range(3*d+7):
        row.append(update(row[-1], 2*D))
    tau = 1 if B else 2
    v = tau+3
    wait = clocks(row[v-1],row[v],d)
    after = clocks(row[v],row[v+1],d+1)
    assert wait == (('021200' if B else '200021')*d)[:d]
    assert after[:d] == (('210121' if B else '121210')*d)[:d]
    assert length(row[v+1],v) == d
    assert after[-2:] == ('20','11','00')[(r-1)%3]
    g = 3*d + 1 + (3-r)%3
    assert [i for i in range(tau,tau+g+1) if bit(row[i],3)] == [tau,tau+g]
    print('d',d,'D',D,'tau',tau,'prep',wait,'at v',after,'gap',g)


def direct():
    # An isolated black at x=0. The copies are outside all relevant cones.
    T,N = 11035, 22121
    x=1
    for t in range(T+1):
        if t >= 1149:
            yield x & ((1<<19)-1)
        x = update(x,N)


def saved(path):
    # Little-endian firing records for the first 64 clocks, from Rule73-Reach.
    with open(path,'rb') as src:
        src.seek(8*(15757804-1))
        a,=struct.unpack('<Q',src.read(8))
        for _ in range(15843385-15757804+1):
            b,=struct.unpack('<Q',src.read(8))
            yield (sum((1-bit(b,i)) << (2*i) for i in range(24)) |
                   sum(bit(a & (a>>1),i) << (2*i+1) for i in range(23)))
            a=b


def comparison(d, real):
    small = d==8
    D, T, g, proof, next_max = ((17,1149,26, (33,36,9,9,2), (11007,11035))
             if small else (46,15757804,69,(18871,162,32,18,10),(15843349,15843385)))
    seed = '10101010000010000010101010101010000010000010101'
    x = (real[0]&((1<<(D+1))-1)) if real else int(seed[::-1],2)
    if not small:
        assert x==int(seed[::-1],2)
    print('start',T,'0..D',''.join(str(bit(x,i)) for i in range(D+1)))
    x = reflected(x,D)
    log, seen = [],{}
    while x not in seen:
        seen[x] = len(log)
        log.append(x)
        x = update(x,2*D)
    u = seen[x]
    p = len(log)-u
    assert p%2==0
    # Add one more full cycle so the time interval across the seam is tested.
    rows = log+log[u:]
    black = [i for i,z in enumerate(rows) if bit(z,3)]
    assert [i for i in black if 4<=i<=4+g] == [4,4+g]
    assert clocks(rows[6],rows[7],d) == (('021200' if small else '200021')*d)[:d]
    assert length(rows[8],T+7) == d
    assert length(rows[5+g],T+4+g)==0
    G=max(b-a for a,b in pairwise(black) if a>=4+g)
    cyc=max(b-a for a,b in pairwise(black) if a>=u)
    M=max(length(rows[i+1],T+i) for i in range(4+g,len(log)))
    print('gap',g,'start of cycle',u,'period',p,'later max gap',G,
          'cyclic max gap',cyc,'later max L',M)
    assert (u,p,G,cyc,M)==proof
    if real:
        diff = next(i for i,z in enumerate(real) if (z^rows[i])&((1<<(D+1))-1))
        diff3 = next(i for i,z in enumerate(real) if bit(z,3)!=bit(rows[i],3))
        assert (diff,diff3)==((23,41) if small else (19,83))
        assert length(real[8],T+7)==d
        assert clocks(real[6],real[7],d)==clocks(rows[6],rows[7],d)
        assert length(real[5+g],T+4+g)==0
        assert all(length(real[i+1],T+i)==length(rows[i+1],T+i) for i in range(4,5+g))
        a,b = next_max
        assert [i for i in range(a,b+1) if bit(real[i-T],3)] == [a,b]
        if small:
            # x=18 supplies the ninth clock parity. No more than 9 need be read.
            assert all(length(real[j+1],T+j) <= 8 for j in range(4+g,a-T+3))
            assert all(bit(real[a-T+4],2*i)==((a+3+i)&1) for i in range(1,10))
        print('same half rows' ,diff,'same x=3 rows',diff3,'true later gap',a,b,b-a)


if __name__ == '__main__':
    for d in range(1,13):
        family(d)
    comparison(8,list(direct()))
    comparison(22,list(saved(sys.argv[1])) if len(sys.argv)>1 else None)
