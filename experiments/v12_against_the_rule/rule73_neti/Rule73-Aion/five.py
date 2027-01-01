"""The first five cells and the first six observations determine one another.
Uses local.py. Bit zero is depth 1. No extra modules needed."""
from local import move, ok
# Direct seed at t=3. The five cells before x=-4 and the next five are all 1.
u=[1]+[0]*25
for _ in range(3):
    u=[int((u[abs(k-1)],u[k],u[k+1]) in [(0,0,0),(0,1,1),(1,1,0)]) for k in range(len(u)-1)]
start=sum(u[5+i]<<i for i in range(10))
assert start==1023
V=[start]
E={}
for v in V:
    E[v]={move(s,13)for s in (v+(k<<10)for k in range(8)) if ok(s,13)}
    for w in E[v]:
        if w not in V:V.append(w)
assert (len(V),sum(len(E[v]) for v in V))==(36,61)
paths=[(v,v&31,str(v&1)) for v in V]
for _ in range(5):
    paths=[(w,a,b+str(w&1))for v,a,b in paths for w in E[v]]
pairs=sorted({(b,a)for v,a,b in paths})
assert len(pairs)==len({a for b,a in pairs})==len({b for b,a in pairs})==7
print(len(paths),'paths',pairs)
collisions=[(b,c,a^d)for b,a in pairs for c,d in pairs if b<c and b[:5]==c[:5]]
assert collisions==[('100100','100101',8)]
print('first split',collisions)
# Exact collision using an artificial interior, without any assertion of seed reachability.
s,t=2786,2562
assert ok(s,26) and ok(t,26) and s^t==224
assert s&31==t&31==2
# These two rows differ only at depths 6, 7 and 8. All output depths j>=20 use
# only depths j-11>=9. At depths 1..22 direct 7-step calculation suffices.
assert move(s,26)==move(t,26)==655872
print('artificial pair',s,t,'one step',move(s,26))
# Two authentic W34 prefixes. Replacing one by the other within a full
# single-seed state yields an artificial row with precisely the same future.
A,B=6738,1212463
s,t=15169628843,15168937995
assert ok(s,34) and ok(t,34) and s^t==887456
assert s&63==43 and t&63==11 and s>>20==t>>20
assert move(s,34)==move(t,34)==706980770
# Centered dependence: output j uses j-11 through j+3; for j>=32 all
# inputs coincide, while j<=31 was verified directly above.
import sys
if 'generate' in sys.argv:
    with open('wall512.bin','rb') as f,open('five.txt','w') as out:
        for i in (A,B):
            f.seek(64*i); print(i,hex(int.from_bytes(f.read(64),'little')),file=out)
from local import trace
x,y=[int(line.split()[1],16) for line in open('five.txt')]
assert (x&((1<<34)-1),y&((1<<34)-1))==(s,t)
for u in (x,y):
    assert ok(u^887456,512) and move(u,512)==move(u^887456,512)
assert next(h for h,(i,j) in enumerate(zip(trace(x,512,55),trace(y,512,55))) if (i^j)&1)==55
print('Real W34 prefixes merge after local replacement. Original pair splits at +55.')
