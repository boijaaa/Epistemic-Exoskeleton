"""Can a proposed prefix occur even one sample after a parity-admissible state?
Read output bits in order. DP state is the last 14 input bits (shifting right)."""
from local import run7, wall, ok
from functools import lru_cache
@lru_cache(None)
def out15(u):
    return run7(u,15)
def pred(x,d,details=False):
    states={wall}
    for j in range(1,d+4):
        nextset=set()
        for z in states:
            for bit in (0,1):
                if (j%2==1 and bit and z<1<<(min(14,10+j)-1)) or (j%2==0 and not bit and (z>>(min(14,10+j)-1))&1):continue
                u=z|(bit<<min(14,10+j))
                if j>=4:
                    if out15(u)!=(x>>(j-4))&1:continue
                    u>>=1
                nextset.add(u)
        states=nextset
        if not states:return j-3
    return 0
if __name__=='__main__':
    for row,flips in zip(open('record.txt'),[[122,126],[131]]):
        m,x=row.split();x=int(x,16)
        assert pred(x,512)==0
        y=x^sum(1<<(j-1) for j in flips)
        print(m,flips,'first impossible width (0 undecided)',pred(y,512))
    for row in open('windows.txt'):
        m,x=row.split();x=int(x,16);assert pred(x,512)==0
    for row in open('five.txt'):
        m,x=row.split();x=int(x,16);assert pred(x,512)==0
        print(m,'replacement first impossible width (0 undecided)',pred(x^887456,512))
