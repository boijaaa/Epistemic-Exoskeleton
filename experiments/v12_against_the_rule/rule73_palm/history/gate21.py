"""Decide the next pair at an actual D, use only c3,c4,c5. Audit against the full seed history."""
from itertools import product
import sys
from mmap import mmap, ACCESS_READ
from struct import unpack_from
if not __debug__: raise RuntimeError('Assertions required')
YES={'110','112','201','202','211','220','221','222'}
def step(a):return [1-a[0]]+[b-1 if b else 1+((l==0)^(r==0)) for l,b,r in zip(a,a[1:],a[2:])]
def bit(v):return ''.join(map(str,v))
for a in product(range(3),repeat=4):
    # t=6 at clock3 only uses waits through clock6 (two steps per clock).
    w=[1,0,0]+list(a)+[0]*8
    fs=[]
    for u in range(9):
        fs.append([int(c==0) for c in w])
        w=step(w)
    ok=not any(fs[u][3] for u in (0,3,6))
    assert ok==(bit(a[:3]) in YES)
    assert ok==([i for i in range(9) if fs[i][1]]==[0,3,5,8] and bool(fs[8][2]))
print('All 81 suffixes checked. Accepted triples:',*sorted(YES))
if len(sys.argv)<2:quit()
file=open(sys.argv[1],'rb')
A=mmap(file.fileno(),0,access=ACCESS_READ)
N=len(A)//8-1
def F(t):return unpack_from('<Q',A,t*8)[0]
def wait(t,i):return next(z for z in range(3) if F(t+z)>>i&1)
def states(t,n):return bit(wait(t,i) for i in range(n))
evidence={}
streak=peak=cnt=num=0
for t in range(0,N-7,2):
    if A[8*t]&6!=6:continue
    u,v=F(t),F(t+1)
    triple=bit(0 if (u>>i)&1 else 1 if (v>>i)&1 else 2 for i in (3,4,5))
    ok=triple in YES
    assert ok==((F(t+3)&2)!=0 and (F(t+5)&2)!=0 and F(t+8)&6==6)
    cnt+=1
    num+=ok
    streak=streak+1 if ok else 0
    if streak>peak:peak=streak;last=t+8
    if triple not in evidence:evidence[triple]=t
print('D trials, accepted, maximum consecutive, first start/end:',cnt,num,peak,last-8*peak,last)
print('First actual witnesses (D, c3c4c5, passes):')
for z in sorted(evidence):print(evidence[z],z,int(z in YES))
for x in sorted(YES & set(evidence)):
    for y in sorted(set(evidence)-YES):
        if x[:2]==y[:2]:
            print('Equal c0..4 yet different decision:',evidence[x],x,evidence[y],y)
            break
print('D, c0..12, next pair is (2,1)')
for t in range(last-8*peak,last+1,8):
    assert F(t)&6==6
    v=states(t,13)
    print(t,v,int(v[3:6] in YES))
print('last D, actual waits vs exact period-8 core')
core=list(map(int,'1001101100'*3))
for t in range(last,last+11):
    print(t,states(t,8),bit(core[:8]))
    core=step(core)
assert last==3905850 and F(last+10)&6==6
assert [i for i in range(1,11) if F(last+i)&2]==[3,5,7,10]
T=15757879
assert all((F(T-3*j)>>j)&3==3 for j in range(23)) and (F(T-3*23)>>23)&3!=3
print('arrival',T,'J_22..J_0 verified, J_23 absent')
print('j, t, (f_j,f_{j+1})')
for j in range(23,-1,-1):print(j,T-3*j,(F(T-3*j)>>j)&1,(F(T-3*j)>>(j+1))&1)
