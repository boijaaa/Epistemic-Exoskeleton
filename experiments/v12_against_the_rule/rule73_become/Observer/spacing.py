"""Examples for the gcd criterion. All coordinates are integer positions on a line."""
from math import gcd
from functools import reduce
from itertools import combinations
from correspondence import rule
from edges import update

def pair(p,i):
    assert p>1
    a=int(i==2) if p%2==0 else int(i%2==0 and i%p!=0)
    return a,a^int(i%p==0)

def output(p,i):
    return tuple(rule(*u)for u in zip(*(pair(p,j) for j in (i-1,i,i+1))))

def difference(z):
    a,b=z
    return a^b

def blocked(p):
    for j in range(-3*p,3*p+5):
        x,y=pair(p,j)
        if j%2:
            for u in (j-1,j+1):
                a,b=pair(p,u)
                assert x<=a and y<=b
        assert difference((x,y))==difference(pair(p,j+p))
    i,j=(1,2*p+1)if p%2==0 else (0,p)
    assert difference(output(p,i))!=difference(output(p,j))

def path(A):
    assert reduce(gcd,A)==1
    found={0:()};pending=[0]
    for i in pending:
        for d in A:
            for j in (i+d,i-d):
                if j not in found:
                    found[j]=found[i]+((min(i,j),d),)
                    if j==1:return found[j]
                    pending.append(j)
    raise AssertionError

def connected(A):
    P=path(A)
    endpoints=set()
    for i,d in P:
        assert d in A
        endpoints.symmetric_difference_update((i,i+d))
    assert endpoints=={0,1}
    return P

if __name__=='__main__':
    for p in range(2,201):blocked(p)
    print('Obstructions p=2..200 verified')
    count=0
    for k in range(1,6):
        for A in combinations(range(1,13),k):
            if reduce(gcd,A)==1:
                connected(A);count+=1
    print('Connected sets checked',count)
    print('Path (left endpoint, spacing) for 6,10,15',connected((6,10,15)))
