"""Check recorded counts for the two type-B exclusion tests."""
from pathlib import Path
root=Path(__file__).parent

def audit(f, header):
    rows=(root/f).read_text().splitlines()
    assert rows[0].rsplit(' ',1)[0]==header
    assert rows[1].startswith('e ')
    assert rows[-1].startswith('DONE step ')
    assert all(a.startswith('step ') for a in rows[2:-1])
    assert rows[-1].split()[3:-1]==rows[-2].split()[2:-1]
    ids=[int(a.split()[1]) for a in rows[2:-1]]
    assert ids==sorted(set(ids))
    counts=[list(map(int,a.split()[2:-1])) for a in rows[2:-1]]
    assert all(all(x<=y for x,y in zip(a,b)) for a,b in zip(counts,counts[1:]))
    return ids,counts[-1]
s='built 45228 B 4080 one 14880 two 45228 leads 323 group 48 time'
u='built 80500 B 5400 one 17400 two 59940 leads 77 group 240 time'
k,x=audit('b0.log',s)
l,y=audit('b1.log',s)
r,z=audit('u7.log',s)
q,w=audit('u0.log',u)
assert k==r[::2] and l==r[1::2] and len(r)==88
assert len(q)==24 and q[0]==0 and q[-1]==5280
c=[a+b for a,b in zip(x,y)]
assert (c[1],c[2],c[-2],c[-1])==(9389949,1401872,2837,0)
assert (w[0],w[1],w[-2],w[-1])==(506062,28962,5821,0)
assert (z[0],z[1],z[-2],z[-1])==(206710,8660,4,0)
print('PASS. Four-row tests, unique four, six-row tests, unique six')
for name,t in [('no matching, at least 3 B',c[1:]),('one matching, at least 3 B',w),('no matching, at least 4 B',z)]:
    print(name,t[0],t[1],t[-2],t[-1])
