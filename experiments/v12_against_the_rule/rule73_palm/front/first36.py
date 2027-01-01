"""Rule 73: exclude T = 18..35 and certify uniqueness at T = 36."""
from front36 import fire, verify
from math import gcd

BLOCK = {
    "A": ("10010100","10100100","10101010","10100100","10010100"),
    "B": ("10010010","10010100","01010101","10010100","10010010"),
    "C": ("01010010","10010010","10101010","10010010","01010010"),
}
SHIFT = {"A":-1,"B":4,"C":1}


def exclude(T,letter):
    g=gcd(T,5)
    size=2*T+g-1
    mod=(1<<size)-1

    def target(n):
        candidates=[i for i in range(5) if (n+T*i-i%g)%5==0]
        assert len(candidates)==1
        i=candidates[0]
        t=(n+T*i-i%g)//5
        return int(BLOCK[letter][i][t%8])

    def previous(n,w,x):
        a=T+(n-1)%g-n%g
        b=2*T+(n-2)%g-n%g
        z=2*w+x
        if x and ((z>>5)&1):return None
        if not (x or ((z>>5)&1) or ((z>>10)&1)):return None
        update=not (((z>>(a+5))&1) or (((z>>a)&1) and (x^((z>>b)&1))))
        if ((z>>(a+10))&1)!=update:return None
        return (n-1)%g,z&mod

    def departures():
        for n in range(40):
            w=sum(target(n+j+1)<<j for j in range(size))
            assert previous(n,w,target(n)) is not None
            if T==36 and n==5:
                assert fire(n)!=target(n)
                continue
            v=previous(n,w,1-target(n))
            if v is not None:yield v

        if T==36:
            # If the last departure from the background is at n=5,
            # try all first differences from the known interface, going down.
            for n in range(4,-2252-size-616,-1):
                w=sum(fire(n+j+1)<<j for j in range(size))
                assert previous(n,w,fire(n)) is not None
                v=previous(n,w,1-fire(n))
                if v is not None:yield v

    # Depth first search. The active stack must never contain a cycle.
    active=set()
    done=set()
    for v in departures():
        if v in done:continue
        stack=[(v,0)]
        active.add(v)
        while stack:
            (n,w),x=stack.pop()
            if x==2:
                active.remove((n,w));done.add((n,w))
                continue
            stack.append(((n,w),x+1))
            u=previous(n,w,x)
            if u is None or u in done:continue
            if u in active:raise RuntimeError("cyclic departure")
            active.add(u);stack.append((u,0))
    return len(done)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    verify()
    for T in range(18,37):
        for a in SHIFT:
            if (SHIFT[a]+T)%8==0:print(T,a,exclude(T,a))
