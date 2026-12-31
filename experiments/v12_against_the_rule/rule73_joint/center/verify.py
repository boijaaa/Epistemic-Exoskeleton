"""Check the two infinite periodic clock configurations by both local rules.
Verify class counts independently using counts of closed paths on the clock graph.
Python 3.10+, run after center.cpp. Does not recheck every exclusion.
"""
from pathlib import Path
import csv
import math
from collections import Counter

witnesses = {
    7: ['01010101010101','10101001010100','01001001010010','01010101001010',
        '01001010100101','10100100101010','00100100100101','01001001001001',
        '01001001001001','00100100100101','10100100101010','01001010100101',
        '01010101001010','01001001010010','10101001010100'],
    8: ['01010101','01001001','00101001','10010100','10100100','10101010',
        '10100100','10010100','00101001','01001001']
}

def check(n,c):
    w,p=len(c),len(c[0])
    def r(i,t):return int(c[i%w][t%p])
    def x(j,t):
        if j%2:return r(j//2,t-1)&r(j//2+1,t-1)
        return 1-r(j//2,t)
    assert all(r(0,t)==t%2 for t in range(p))
    assert next(h for h in range(1,p+1) if all(r(1,t)==r(1,t+h) for t in range(p)))==n
    assert all(r(i,t)==r(-i,t) for i in range(w) for t in range(p))
    for t in range(p):
        for i in range(w):
            if r(i,t):
                g=2+(r(i-1,t)^r(i+1,t))
                assert r(i,t+g) and not any(r(i,t+j) for j in range(1,g))
            assert any(r(i,t+j) for j in range(3))
        for j in range(2*w):
            assert x(j,t+1)==(73>>(4*x(j-1,t)+2*x(j,t)+x(j+1,t)))&1
    for offset in range(0,p,2):
        assert any(tuple(r(2*m+i,7*m+3+offset) for i in [-2,-1,0])!=(0,1,1)
                   for m in range(math.lcm(w,p)))
    print('clock 1 period',n,'spatial cells',2*w,'temporal period',p,'verified; no fixed even phase fits every wall')

if __name__=='__main__':
    for n,c in witnesses.items():check(n,c)
    path=Path(__file__).resolve().parent
    with open(path/'cases.csv') as f:
        lines=list(csv.DictReader(f))
    pairs=Counter((int(a['least_period']),a['status']) for a in lines)
    with open(path/'counts.csv') as f:counts=list(csv.DictReader(f))
    totals=Counter()
    # Number of legal p-periodic words including smaller periods, via trace(A^p)
    # for wait states 0,1,2, with edges 0->1,0->2,1->0,2->1.
    B=[[int(i==j) for j in range(3)] for i in range(3)]
    primitive={}
    excluded=[]
    for n,row in enumerate(counts,1):
        B=[[b,a+c,a] for a,b,c in B]
        primitive[n]=sum(B[i][i] for i in range(3))-sum(m for d,m in primitive.items() if n%d==0)
        assert n==int(row.pop('least_period'))
        total=int(row.pop('classes'))
        assert total*(n//math.gcd(n,2))==primitive[n]
        assert sum(map(int,row.values()))==total
        for s,k in row.items():
            if s!='impossible':assert pairs[(n,s)]==int(k)
            totals[s]+=int(k)
        if total==int(row['wall'])+int(row['impossible']):excluded.append(n)
    for n,c in witnesses.items():
        assert any(a['first_clock']==c[1] and a['status']=='ambiguous' for a in lines)
    print('total',sum(totals.values()),dict(totals))
    print('all classes excluded (including empty sets)',excluded)
