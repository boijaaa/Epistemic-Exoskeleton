"""Wall phase, exact parity, and the small-time cases in the proof (Python 3.10+)."""
from itertools import product
from pathlib import Path
def step(a):
    return [w-1 if w else 1+int((a[i-1]==0) != (a[(i+1)%len(a)]==0)) for i,w in enumerate(a)]
def move(a):
    return [a[0] - 1 if a[0] else 1] + step(a)[1:-1]+[1 if not a[-1] else 0]

def wall():
    # ECA cells at x=4m-4 through x=4m+12 when m>=4.
    z='10000000101011100'
    def wait(i):
        return 0 if z[i]=='0' else 1+((73>>int(z[i-1:i+2],2))&1)
    assert [wait(i) for i in range(2,14,2)]==[0,0,0,1,1,2]
    # Enumerate h-5 through h-1 and h+6.  Only h-1 is constrained.
    trials=0
    for u in product(range(3),repeat=6):
        if u[4]==0:continue
        a=[1]*8+list(u[:5])+[0,0,0,1,1,2]+[u[5]]+[1]*8
        h=13
        for q in range(7):
            assert (a[h+1]==a[h+2]==0)==(q==0)
            for m in range(q%2,6,2):
                for pattern in ('001000','211120'):
                    assert any(a[h+j]!=int(pattern[(2*m-2+j)%6]) for j in range(-2,4))
            trials+=1
            a=step(a)
    print('wall-neighborhood tests',trials)

def early():
    a=[1]+[0]*4099
    C=0
    for t in range(4096):
        m,q=divmod(t-3,7)
        if m>=4:
            if t==31: assert C==sum(a[1:9])%2
            assert (sum(a[1:2*m+1])+m+(q>0)+C)%2==0
            if q==0:assert a[2*m-1:2*m+5]==[0,0,0,1,1,2]
        if t%2:
            for pattern in ('001000','211120'):
                if ''.join(map(str,a[1:7]))==pattern:
                    if t<101:print('early',t,pattern,C)
                    count=0
                    while ''.join(map(str,a[1+6*count:7+6*count]))==pattern:count+=1
                    assert t>=21*count+18
        C^=(a[1]==a[0]==0)
        a=move(a)
    print('orbit tests',4096)
def bounds():
    lower={}
    for line in Path('bounds.txt').read_text().splitlines():
        if line.startswith('#'):continue
        q,pat,c,md,*data=map(int,line.split())
        assert len(data)==11
        assert min(i for i,v in enumerate(data) if v)==md
        lower[q,pat,c]=md
    assert len(lower)==28
    print('Minimum t - 21n by n parity, pattern, C')
    for b in [0,1]:
        for pat in (1000,211120):
            for c in range(2):
                s=min(7*d+3+q for q in range(7) for d in range(lower[q,pat,c],14) if (d+b+q)%2==0)
                print(b,f'{pat:06}',c,s)
                assert s>=18
if __name__=='__main__':
    wall()
    early()
    bounds()
