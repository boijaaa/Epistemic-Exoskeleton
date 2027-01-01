"""Nine steps before a birth. Prove the 3-clock grammar and decode its boundary.
Run without -O. No trajectory or randomized assumptions in the finite proof."""
from itertools import product
from functools import lru_cache
H={'100':['011'],'011':['111'],'111':['000'],'000':['100'],
   '101':['001','002'],'121':['001','002'],'110':['010','012'],'120':['010','012'],
   '001':['110'],'002':['101','120','121'],'010':['101','120','121'],'012':['101','120','121']}
alphabet=[''.join(x) for x in product('012',repeat=3)]
@lru_cache(None)
def F(w):
    a,b,c=w
    return '0' if b=='2' else str(int(b)+((a==b)^(c==b)))
@lru_cache(None)
def fold(w):
    if len(w)==1:return w
    return fold(''.join(F(w[i:i+3]) for i in range(len(w)-2)))
@lru_cache(None)
def phi(a,b,c):
    w=a+b+c
    return ''.join(fold(w[i:i+7]) for i in range(3))
def necessity():
    # t-11 is even. Window [-4,4] around 0 with reflection.
    # The output at t-3 is fold(w), at t-9 it is F(w[3:6]).
    # Keep tail of length 8, the last complete block plus partial block
    # (or the partial block at the start), and a persistent error flag.
    S=set()
    for a in product('012',repeat=4):
        p=''.join(a); w=p[::-1]+'1'+p
        assert fold(w)=='1'
        S.add((w[1:],F(w[3:6]),False))
    seen={}
    i=1
    while (i%6,frozenset(S)) not in seen:
        seen[i%6,frozenset(S)]=i
        T=set()
        for h,u,bad in S:
            for x in '012':
                w=h+x
                if fold(w)!='100'[i%3]:continue
                v=u+F(w[3:6]); fail=bad
                if len(v)==3:
                    fail=fail or v[0]!='1' or v not in H
                elif len(v)==6:
                    fail=fail or v[3:] not in H.get(v[:3],())
                    v=v[3:]
                T.add((w[1:],v,fail))
        S=T; i+=1
        if i%3==0:
            assert S and not any(bad for h,u,bad in S)
            print('columns',i,'states',len(S),'invalid',0)
    print('repeat',i,'=',seen[i%6,frozenset(S)])
    assert i>6 and seen[i%6,frozenset(S)]>=3
def prove_table():
    assert all(b[0]!=c[0] for b in H for c in H[b])
    assert all(b in H['0'+b[:0:-1]] for b in H if b[0]=='1')
    valid=0
    for b in H:
        prior=[a for a in H if b in H[a]]
        for c in alphabet:
            outputs={phi(a,b,c) for a in prior}
            assert len(outputs)==1
            y,=outputs
            assert y[0] in '12'
            if c in H[b]:
                assert y=='100'
                valid+=len(prior)
    assert valid==44
    print('internal triples',valid,'boundary pairs',len(H)*27)
def prefix(words):
    if not words or words[0] not in H or words[0][0]!='1':return 0
    i=1
    while i<len(words) and words[i] in H[words[i-1]]:i+=1
    return i
def delta(v):
    # First failing three-clock block of t-3. How many further pairs?
    assert v!='100'
    if v[0]=='0':return -1
    if v[0]=='2' or v[1]=='1':return 0
    return 1
def decode(words):
    L=prefix(words)
    assert 2<=L<=len(words)-2
    a,b,c,d=words[L-2:L+2]
    u=phi(a,b,c);v=phi(b,c,d)
    if u!='100':return L,3*(L-1)+delta(u),u,v
    # If v were 100 too, necessity would extend H past L on a genuine history.
    assert v!='100'
    return L,3*L+delta(v),u,v
if __name__=='__main__':
    necessity();prove_table()
    for p in ('120010101111011','120010101010220'):
        print(p,decode([p[i:i+3]for i in range(0,len(p),3)]))
