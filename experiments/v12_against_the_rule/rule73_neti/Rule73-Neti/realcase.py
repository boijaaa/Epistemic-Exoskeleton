"""Two independently checked single-black episodes with incompatible nine-step pasts."""
from celltest import step,radius
def row(x,d):return format(x%2**d,'0%db'%d)[::-1]
cases=(52273,285881)
x=1;W={}
for t in range(cases[-1]+1):
    if any(T-12<=t<=T for T in cases): W[t]=x
    x=step(x)
for t in cases:
    assert radius(W[t-1])==1 and radius(W[t])>=28
    assert row(W[t-3],30)=='100000'*5
    assert row(W[t-6],30)==('001000000010'*3)[:30]
    print(t,'width',2*radius(W[t])-1)
    for u in (12,9,6,3,1):print(t-u,row(W[t-u],30))
z=row(W[cases[-1]-9],30)
assert z[1]!=z[25]
