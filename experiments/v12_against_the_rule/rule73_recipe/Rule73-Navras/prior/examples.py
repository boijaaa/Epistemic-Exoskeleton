"""Checks on the trace computed from one black cell. No modified evolution."""
from sys import argv
from collections import Counter
from mmap import mmap,ACCESS_READ
from threshold import WORDS,LENGTH,PAD,cost
from incoming.phase import phase
if not __debug__:
    raise RuntimeError("Keep assertions enabled")
f=open(argv[1],'rb')
F=memoryview(mmap(f.fileno(),0,access=ACCESS_READ)).cast("Q")
def c(t,i):
    return 0 if F[t]>>i&1 else 2-(F[t+1]>>i&1)
def clocks(t,j,k):
    return ''.join(str(c(t,i)) for i in range(j,k+1))
def black(t):
    return F[t-1]&6==6
def large():
    a=1
    for t in range(2,len(F)-1):
        if black(t):
            if t-a>3:yield a,t
            a=t

P=phase()
def wave(a,b):
    n=(b-a-1)//3
    out=[]
    for i in range(n,-1,-1):
        r=b+2-3*i
        assert (F[r]>>i)&3==3
        w=tuple(c(r,j) for j in range(i+2,i+9))
        out.append(P[w])
    assert all((y-x)%8==1 for x,y in zip(out,out[1:]))
    return ''.join(map(str,out))

def check(a,b,u,v):
    assert (b-a)>3 and v-u>=29
    T=b+2
    d=u-b
    h=(v-u-1)//3
    assert d in WORDS
    assert (b-a-1)//3<=4
    assert 0<=u-a<=15
    motif=WORDS[d]
    k=len(motif)
    w=clocks(T,1,h+6)
    m=next(j for j,s in enumerate(w) if s!=motif[j%k])
    assert m>=LENGTH[d]
    z=w[m:m+3]
    assert len(z)==3 and h==m-cost(d,m%k,z)
    for j in (1,2,3):
        for e in (-1,0):
            n=12*j+e
            assert (h>=n)==(m>=n+PAD[d])
    code=wave(a,b)
    assert int(code[-1])=={5:0,3:2,0:5}[d]
    wave(u,v)
    return d,m,h

if len(F)>=80_000_002:
    for a,u,expect,bit in [(4_528_866,4_528_870,59,1),(15_757_808,15_757_812,69,0)]:
        assert black(a) and next(j for j in range(1,70) if black(a+j))==expect
        assert clocks(u,0,19)=='10'*10 and (F[u]>>20)&1==bit
        print('test n=19',a,u,clocks(u,0,19),bit,expect)
    for a,x,child in [(8_460_284,8_461_161,26),(31_850_668,31_855_405,28),
                      (10_160_040,10_370_064,47),(17_003_266,17_315_384,45)]:
        n=8 if a<9_000_000 or a>30_000_000 else 14
        times=[i for i in range(a,x+child+1) if black(i)]
        peaks=[(b,t) for b,t in zip(times,times[1:]) if (t-b-1)//3>=n]
        b=a+(27 if n==8 else 45)
        assert peaks==[(a,b),(x,x+child)]
        print('twins',a,b,n,wave(a,b),'next',x,child,(child-1)//3)
    for a,x,n,g,off in [(8_460_284,31_850_668,8,27,78),(10_160_040,17_003_266,14,45,67)]:
        assert wave(a,a+g)==wave(x,x+g)
        assert next(j for j in range(120) if black(a+j)!=black(x+j))==off
        for j in range(-1,g+3):
            w=n+8-max(0,(j+1-g-2+3*n)//3)
            assert clocks(a+j,0,w)==clocks(x+j,0,w)
        if n==8:
            assert all(clocks(a+j,0,16)==clocks(x+j,0,16) for j in range(-1,39))
            for u,bit in [(8_461_161,1),(31_855_405,0)]:
                j=u+4
                assert clocks(j,0,8)=='010101010' and (F[j]>>9)&1==bit
        print('twin history verified through arrival',a,x,'first x3 difference',off)
    assert [j for j in range(59) if black(33491841+j)]==[0,26,29,31,58]
    assert [j for j in range(80) if black(15757808+j)]==[0,69,72,74,79]
    assert wave(15757808,15757877)[-1]=='0'
    print('next at equal length 8',33491841,26,3,2,27)
    print('record and next gaps',15757808,69,3,2,5)
    assert check(15_757_798,15_757_803,15_757_808,15_757_877)==(5,25,22)
    print('record T',15_757_805,clocks(15_757_805,1,28),'clock26',c(15_757_805,26))

counts=Counter()
post=(0,0,0)
e=iter(large())
a,b=next(e)
best={d:(0,0,0) for d in WORDS}
for u,v in e:
    if v-u>=29:
        d,m,h=check(a,b,u,v)
        counts[d]+=1
        best[d]=max(best[d],(m,h,-b-2))
    if u>=15757877:post=max(post,((v-u-1)//3,v-u,u))
    a,b=u,v
for d in sorted(WORDS):
    m,h,t=best[d]
    print('d count max_match height T',d,counts[d],m,h,-t)
print('total',sum(counts.values()))
print('after record',post)
