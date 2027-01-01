"""Independent Rule 73 verifier for the 36-time, 5-clock interface."""
from pathlib import Path
from math import gcd

header, outer, middle = Path(__file__).with_name("front36.txt").read_text().splitlines()
assert header == "B 36 5 616 2257"
assert len(outer) == 616 and len(middle) == 2257
assert set(outer + middle) == {"0","1"}
block = ("10010010","10010100","01010101","10010100","10010010")


def core(n):
    i = (-n) % 5
    t = (n+36*i)//5
    return int(block[i][t%8])


def fire(n):
    if n > 5:
        return core(n)
    if n >= -2251:
        return int(middle[n+2251])
    return int(outer[(n+2252+615)%616])


def verify():
    inner = "".join(str(core(i)) for i in range(40))
    for w in (inner, outer):
        assert (w+w).index(w, 1) == len(w)
    for n in range(-2252-36-616,6+36+40):
        a,b,c = (fire(n+k) for k in (0,5,10))
        assert not (a and b) and (a or b or c)
        assert c == (not (b or (a and (fire(n-36)^fire(n+36))))), n
    for t in range(16,24):
        assert fire(5*t-72)==t%2
    print("primitive helical periods",len(inner),len(outer))
    print("clock space periods",*[len(w)//gcd(len(w),36) for w in (inner,outer)])
    print("time periods",*[len(w)//gcd(len(w),5) for w in (inner,outer)])


def pair(j,t,func=fire):
    n=5*t-36*(j+2)
    return str(1-func(n))+str(func(n-5)*func(n-41))


def sample():
    a=pair(0,24)
    b="".join(pair(j,24,core) for j in range(1,11))
    c="".join(pair(j,24) for j in range(1,64))
    d="".join(pair(j,24) for j in range(64,218))
    for m in range(8):
        s=a+b*m+c+d*2
        assert s=="".join(pair(j,24+72*m) for j in range(len(s)//2))
    print("literal",a)
    print("growing",b)
    print("transition",c)
    print("tail",d)
    # Verify two sample steps by direct ECA on a padded window.
    x=a+c+d*4
    for step in range(1,145):
        padded=x[1]+x
        x="".join(str((73>>int(padded[i:i+3],2))&1) for i in range(len(x)-1))
        if step%72==0:
            assert x==(a+b*(step//72)+c+d*4)[:len(x)]
    print("Rule 73 direct check passed, 144 steps")


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    verify()
    sample()
