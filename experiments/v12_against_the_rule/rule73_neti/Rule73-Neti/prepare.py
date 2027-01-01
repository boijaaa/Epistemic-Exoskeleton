"""Necessary and sufficient clock-word test for a central collision of width >= 4*n-1."""
from itertools import product
def tick(x):
    return ''.join(str(1+((a=='0')^(b=='0')))if c=='0' else str(int(c)-1) for a,c,b in zip(x[1]+x,x,x[1:]))
def target(a,n):
    return a[:n]==('100'*n)[:n] and a[n] in ('12','02','0')[n%3]
def brute(a,n):
    b=tick(a);c=tick(b)
    return b[1]!='0' and c[:n]=='1'*n
if __name__=='__main__':
    for n in range(2,12):
        good=[]
        for t in product('012',repeat=n+1):
            a='1'+''.join(t)
            if target(a,n)!=brute(a,n):
                raise AssertionError((n,a,tick(a),tick(tick(a)),target(a,n),brute(a,n)))
            if target(a,n):good.append(a)
        print(n,good)
