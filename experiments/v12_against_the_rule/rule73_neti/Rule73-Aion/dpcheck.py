"""Independent, left-to-right predecessor search in ordinary strings."""
from functools import lru_cache
def valid(x,p):
    return all((k+p)%2==0 or x[k]=='0' or ((k==0 or x[k-1]=='1') and (k+1==len(x) or x[k+1]=='1')) for k in range(len(x)))
@lru_cache(None)
def seven(s):
    for _ in range(7):s=''.join('1' if s[i:i+3] in ('000','011','110')else '0'for i in range(len(s)-2))
    return s
def possible(x,d):
    target=format(x%(1<<d),'0%db'%d)
    s={format(v,'014b')for v in range(1<<14) if valid(format(v,'014b'),(d+3)%2)}
    pad='10000000101'
    for i,b in enumerate(target):
        a=pad[11-d+i] if i>=d-11 else '01'
        seq={v+c for v in s for c in a if valid(v[-1:]+c,(d+3-i-13)%2)}
        s={v[1:]for v in seq if seven(v)==b}
        if not s:return False
    return True
for fn,edits in [('record.txt',[([122,126],152),([131],131)]),('five.txt',[([6,8,10,12,16,17,19,20],291),([6,8,10,12,16,17,19,20],45)])]:
    for line,(flips,d) in zip(open(fn),edits):
        m,z=line.split(); x=int(z,16);y=x^sum(1<<(v-1)for v in flips)
        assert possible(x,d)
        assert possible(y,d-1) and not possible(y,d)
        print(m,'reversed scan confirms failure at',d,flush=True)
