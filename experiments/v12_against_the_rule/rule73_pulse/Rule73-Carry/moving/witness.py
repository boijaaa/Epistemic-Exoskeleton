"""Exact clock solution. No input files. Python 3."""
if not __debug__: raise RuntimeError("Enable assertions.")
# W(u) differs from the undisturbed pair from times 1 to 29.
table = "12 01 20 11 00 12 01 20 11 00 21 10 02 11 00 11 00 11 00 22 11 00 22 11 00 21 10 02 11".split()
def pair(u):
    if 1 <= u <= len(table):
        return tuple(map(int, table[u-1]))
    return ((-u)%3,)*2
def clock(i,t):
    j,r=divmod(i,2)
    return pair(t-10*j)[r]
for t in range(-12,43):
    for i in (0,1):
        c=clock(i,t)
        n=c-1 if c else 1+((clock(i-1,t)==0) ^ (clock(i+1,t)==0))
        assert n==clock(i,t+1),(i,t,n,clock(i,t+1))
assert all(clock(i,0)==0 for i in [-2,-1,0,1])
print("A front shifts 2 clocks every 10 ticks. All checks passed.")

# Superpose copies, using shifts by multiples of 60.  At a single step
# only W(t-10), W(t), W(t+1), W(t+10) are consulted. Adjacent supports
# are separated by at least 32 in the argument u, which exceeds 20.
assert 60%3==0 and 61-len(table)>20
assert pair(2)[0]==0 and (-2)%3!=0
# Explicit two-letter blocks, including the cell-level readout.
for mask in range(4):
    def train(i,t):
        j,r=divmod(i,2)
        u=t-10*j
        n,v=divmod(u,60)
        return pair(v)[r] if n in (0,1) and mask>>n&1 else (-u)%3
    for i in (0,1):
        for t in range(-12,103):
            c=train(i,t)
            n=c-1 if c else 1+((train(i-1,t)==0) ^ (train(i+1,t)==0))
            assert n==train(i,t+1)
    for n in (0,1):
        assert (train(0,60*n+2)==0)==bool(mask>>n&1)
        assert (train(-12*n,2)==0)==bool(mask>>n&1)
print("The separated pulses carry arbitrary binary choices.")
