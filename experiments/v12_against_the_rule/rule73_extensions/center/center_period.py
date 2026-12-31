"""Parity test for the unresolved center clocks, using Python 3.10+."""
import csv, sys
from pathlib import Path
from math import gcd,lcm
from collections import Counter

def read(path):
    rows=[]
    with Path(path).open(encoding='utf-8') as f:
        for z in csv.DictReader(f):
            if z['status'] not in ('ambiguous','slow'):continue
            q=int(z['least_period'])
            w=z['first_clock']
            assert len(w)==lcm(2,q)
            assert set(w)=={'0','1'}
            assert q==next(a for a in range(1,len(w)+1) if w[a:]+w[:a]==w)
            for t,c in enumerate(w):
                if c=='1':
                    assert w[(t+1)%len(w)]=='0'
                    assert w[(t+2)%len(w)]!=w[(t+3)%len(w)]
            old=lcm(28,q//gcd(2,q))
            parity=w[1::2].count('1')*(2*old//len(w))%2
            rows.append((q,w,old,parity))
    return rows

def main(path):
    assert __debug__
    r=read(path)
    assert len(r)==5491
    print('Unresolved',len(r))
    print('Cases with doubled requirement',sum(f for _,_,_,f in r))
    print('By least period',sorted(Counter(q for q,_,_,f in r if f).items()))
    print('p,prior,excluded,remaining')
    for p in range(504,1009,28):
        old=[(q,w,d,e) for q,w,d,e in r if p%d==0]
        assert old==[(q,w,d,e) for q,w,d,e in r if 2*p%q==0]
        new=[(q,w,d,e) for q,w,d,e in old if p%(d*(e+1))==0]
        assert new==[(q,w,d,e) for q,w,d,e in old if not (w*(2*p//len(w)))[1::2].count('1')%2]
        print(p,len(old),len(old)-len(new),len(new),sep=',')
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).parent/'cases.csv')
