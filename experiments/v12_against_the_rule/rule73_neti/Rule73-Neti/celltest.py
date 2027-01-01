"""Center starts at bit zero, with black=1. Direct cell test three steps before birth."""
from collections import deque,Counter
def step(x):
    a=(x<<1)|((x>>1)&1)
    b=x>>1
    return (~(a|x|b))|(x&(a^b))
def radius(x):
    d=x^(-(x&1))
    return (d&-d).bit_length()-1
def threshold(x,n):
    assert n>=2
    r,j=divmod(n,3)
    if x & ((1<<(6*r))-1) != ((1<<(6*r))-1)//63:return False
    z=x>>(6*r)
    if j==0:return z&1==1
    if j==1:return z&15 in (1,13)
    return z&63==1
def test(T):
    a=1;b=step(a);c=step(b)
    sizes=Counter()
    for u in range(0,T-2,2):
        d=step(c);size=radius(d)//2 if radius(c)==1 else 0
        if size>=2:
            assert threshold(a,size)
            sizes[4*size-1]+=1
        assert not threshold(a,max(2,size+1))
        a,b,c=c,d,step(d)
    print('Time limit',T,'large collisions',sum(sizes.values()),'counts',sorted(sizes.items()))
if __name__=='__main__':test(100000)
