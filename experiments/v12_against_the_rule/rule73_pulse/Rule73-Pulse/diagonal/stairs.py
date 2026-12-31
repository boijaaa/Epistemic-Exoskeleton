"""Rule 73. Exact finite checks for the diagonal contact lemma."""
from itertools import product
from functools import lru_cache
if not __debug__:raise RuntimeError("Keep assertions enabled")
def step(a,b,r):
    x=(b,)+a+(r,)
    return tuple(v-1 if v else 1+int((x[i-1]==0)!=(x[i+1]==0)) for i,v in enumerate(a,1))
def check(z):
    S={(0,1)+z}
    for _ in range(3):
        S={step(a,b,r) for a in S for b,r in product((0,1),repeat=2)}
    return {a[1:] for a in S if a[1:3]==(0,1) and (len(z)==1 or a[3]!=1)}
def show(x):return ''.join(map(str,x))
for m,expected in [(1,{'0','2'}),(2,{'01','20','21'})]:
    ok={show(z):set(map(show,check(z))) for z in product(range(3),repeat=m) if check(z)}
    print(m,ok)
    assert set(ok)==expected and all(v=={'010'[:m+1]} for v in ok.values())
@lru_cache(None)
def move(x):
    S={(0,)+x}
    for b in (0,2,1):
        S={step(a,b,r) for a in S for r in (0,1)}
    return {a[:-1] for a in S}
def main():
    X=set(product(range(3),repeat=8))
    cycle=('001021','220022','022002','102200','002120','220101','021201','101022')
    for j in range(67):
        for k,h in [(2,10),(4,20),(5,49),(6,66)]:
            if j==h:
                edges={(show(x[:k]),show(y[:k])) for x in X for y in move(x)}
                ref={(a[:k],b[:k]) for a,b in zip(cycle,cycle[1:]+cycle[:1])}
                assert edges==ref
                print('step',j,'size',len(X),'width',k,sorted(edges))
        Y={y for x in X for y in move(x)}
        assert Y<=X
        if j==66: assert X==Y and len(X)==27
        X=Y
    for s in cycle:
        paths={((0,)+x,'1') for x in X if show(x[:6])==s}
        for j in range(16):
            paths={(y,z+str(int(y[0]==0))) for x,z in paths for r in (0,1) for y in [step(x,j%2,r)]}
        words={v for x,v in paths}
        assert len(words)==1
        print(s,words.pop())
if __name__=='__main__':main()
