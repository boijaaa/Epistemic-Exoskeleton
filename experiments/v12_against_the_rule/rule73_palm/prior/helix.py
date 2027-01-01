"""Rule 73. Exact finite cut for the periodic-wall extension problem only.
No assumption about the onset of a periodic template. Python 3.10+.
"""
from itertools import product
import sys

def words(n):
    return [''.join(w) for w in product('01', repeat=n)
            if '11' not in ''.join(w) and '000' not in ''.join(w)]

def matrix(n):
    # Latest temporal word a has length n. Its right neighbor's latest word c
    # has length 7-n. Only a & b is needed from that neighbor's older part b.
    ok=set(words(7))
    return [[len({int(a,2)&int(b,2) for b in words(n) if b+c in ok})
             for c in words(7-n)] for a in words(n)]

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def bound(q):
    m=mm(matrix(3),matrix(4))
    assert m==[[13,20,15,15],[17,28,20,20],[18,30,22,22],[22,35,26,26]]
    a=m
    for _ in range(q-1):a=mm(a,m)
    return sum(a[i][i] for i in range(4))

def boundary(s):
    if s<=6:return int(s%6 in (5,0))
    return int("001100110001100"[s-7])

def check_wall():
    table=(5,3,1,10,9,8,5,12,4,10,6,2)
    for s in range(6):
        for k in range(4):
            assert 1-((table[(2*s+3*k-2)%12]>>((-k)%4))&1)==boundary(s)
    # h = 2m-1. At the wall time, relative index j=i-h has s=13-7j.
    # Only c[-1] in {1,2} and c[0..11]=000112200112 are prescribed.
    # Six phases need at most three clocks to the left of j=-1.
    values={s:set() for s in range(7,22)}
    for xs in product(range(3),repeat=3):
        for e in (1,2):
            c=dict(enumerate(list(xs)+[e]+list(map(int,'000112200112')),-4))
            for u in range(7):
                for j,v in c.items():
                    s=13+2*u-7*j
                    if s in values:values[s].add(int(v==0))
                c={i:v-1 if v else 1+((c.get(i-1)==0)^(c.get(i+1)==0))
                   for i,v in c.items()}
    assert all(values[s]=={boundary(s)} for s in values),values
    for s in range(-6,15):
        assert boundary(s+4)==int(not(boundary(s+2) or
               (boundary(s) and (boundary(s+7)^boundary(s-7)))))

def solve(q, compact=True, max_rows=None):
    """Return first empty s, or None if extension exists. Only small q feasible.
    With compact=False the state is a direct 14-line F buffer, with compact=True
    it is the equivalent 7-line (F,J) buffer. No heuristics or size cutoff.
    """
    assert q>0
    mask=(1<<q)-1
    def r(bits,d):
        # output bit k is input bit k-d
        d%=q
        return ((bits<<d)|(bits>>(q-d)))&mask
    def extend(state):
        if compact:
            f,j=state[0]
            g=r(state[2][0],1); h=r(state[4][0],2)
            if g&h or (f|g|h)!=mask:return
            # j' is left simultaneous firing seen from the new line s+7.
            jp=r((mask^g^h)^j,-4)
            f0=r(f,-4)
            y=r(state[5][0],-1); z=r(state[3][0],-2)
            # y,z are its predecessor firings at temporal lags 1 and 2.
            if (y&jp) or (y|z|jp|(mask^f0))!=mask:return
            forced=jp|(mask^(y|z))
            free=(mask^f0)&(mask^y)&z
            u=free
            while True:
                yield state[1:]+((forced|u,jp),)
                if not u:break
                u=(u-1)&free
        else:
            # Direct implementation, independent of the J compression.
            a=state
            y,z=r(a[12],-1),r(a[10],-2)
            for u in range(1<<q):
                if u&y or (u|y|z)!=mask:continue
                if r(a[11],2)==(mask^(r(a[9],1)|(a[7]&(r(u,4)^r(a[0],-4))))):
                    yield a[1:]+(u,)
    def start(s):
        return mask*boundary(s)
    if compact:
        S={tuple((start(s),start(s)&start(s-7)) for s in range(15,22))}
    else:
        S={tuple(start(s) for s in range(8,22))}
    cap=bound(q) if compact else 144**q
    if max_rows is not None:cap=min(cap,max_rows)
    for i in range(1,cap+1):
        S={b for a in S for b in extend(a)}
        if not S:return 21+i
    if max_rows is not None and max_rows<(bound(q) if compact else 144**q):
        raise RuntimeError("Insufficient search depth")
    return None

if __name__=='__main__':
    check_wall()
    for q in map(int,sys.argv[1:] or range(1,10)):
        s=solve(q)
        if q<=5:assert solve(q,False)==s
        print(q, bound(q), s if s is not None else 'extension exists',flush=True)
