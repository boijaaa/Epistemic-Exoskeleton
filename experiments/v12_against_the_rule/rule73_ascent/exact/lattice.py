"""Whole-cell period 12, and a family of periodic initial conditions.
The proof for all sizes uses translation invariance and the incompatible periods.
"""
def step(a):
    return ''.join(str((73>>int(a[i-1]+a[i]+a[(i+1)%len(a)],2))&1) for i in range(len(a)))
def ring(a,b,m):
    return ''.join('0' if a[2*i]=='0' else '1' if b[2*i]=='0' else '2' for i in range(1,6*m+2))
a='1'+'0'*11
rows=[]
for j in range(8):
    print(j,a)
    rows.append(a);a=step(a)
assert rows[5]==rows[7] and rows[5]!=rows[6]
for m in range(1,97):
    p=24*m+4
    a=sum(1<<(x%p) for x in range(-12*m,12*m+1,12))
    mask=(1<<p)-1
    def eca(x):
        l=(x<<1)|(x>>(p-1))
        r=(x>>1)|((x&1)<<(p-1))
        return ((x&(l^r))|~(l|x|r))&mask
    def asrow(x):return format(x,'0%db'%p)[::-1]
    b=eca(a);c=eca(b)
    assert ring(asrow(b),asrow(c),m)=='211120'*m+'1'
    k=9*m-3
    seq=[]
    for t in range(10+2*k):
        if t>=3 and a&4==0:seq.append(t)
        assert (a&1)==(1-t%2)
        a=eca(a)
    assert seq==[3,*range(6,7+2*k,2),9+2*k]
    # Both desired phases conflict with translation by p on the larger window.
    for phase in (0,6):
        assert any((x-phase)%12==0 and (x+p-phase)%12!=0
                   for x in range(-12*m-12,12*m+13-p))
print('periodic examples verified, m=1..96')
