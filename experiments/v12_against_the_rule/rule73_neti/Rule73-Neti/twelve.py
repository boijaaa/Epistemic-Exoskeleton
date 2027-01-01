"""Further decimation for the deterministic cycle, at t-12."""
from itertools import product
from peel import F
def tick(a,b,c):return '1' if b=='2' else ('0' if b=='1' else str(1+((a=='0')^(c=='0'))))
def three(w):return tick(*(F(w[j:j+3])for j in range(3)))
def test(p):
    S=set()
    for a,b in product('012',repeat=2):
        w=b+a+'0'+a+b
        assert three(w)==p[0]
        S.add((w[1:],False))
    seen={}; i=1
    while (i%12,frozenset(S)) not in seen:
        seen[i%12,frozenset(S)]=i
        T=set()
        for h,m in S:
            for x in '012':
                w=h+x
                if three(w)!=p[i%12]:continue
                expected=(i//6)%2==(p[:3]=='100')
                bad=m or (i%6==2 and (w[2]!='0')!=expected)
                T.add((w[1:],bad))
        S=T;i+=1
        if i%3==0 and i>=6:
            assert S and not any(m for _,m in S)
            print(p,i,len(S),'invalid',0)
    print('repeat',i,seen[i%12,frozenset(S)])
    assert seen[i%12,frozenset(S)]>=6
if __name__=='__main__':
 for p in ('100011111000','111000100011'):test(p)
