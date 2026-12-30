"""One teaching word for a multiplier of any size, with m carry states.
The internal word is least-significant digit first.
"""
from itertools import product
from visible import output

def width(b,m):
    assert b>=2 and m>=2
    k,B=1,b
    while B<m:
        k+=1
        B*=b
    return k,B

def teach(b,m):
    k,B=width(b,m)
    zeros=[0]*(2*k)
    word=zeros.copy()
    for r in range(m):
        x=(r*B+m-1)//m
        w=[]
        for _ in range(k):
            x,p=divmod(x,b)
            w.append(p)
        assert not x
        for p in range(b):
            word.extend(w)
            word.append(p)
            word.extend(zeros)
    return word

def audit(b,m,w,y):
    k,B=width(b,m)
    assert len(w)==len(y)==2*k+b*m*(3*k+1)
    assert all(0<=x<b for x in w+y)
    def value(seq):
        x=0
        for p in reversed(seq):x=x*b+p
        return x
    def reset(i):
        assert w[i:i+2*k]==[0]*(2*k)
        assert y[i+k:i+2*k]==[0]*k
        return value(y[i:i+k])
    assert reset(0)==0
    i=2*k
    targets=set()
    for r in range(m):
        prefix=w[i:i+k]
        assert m*value(prefix)//B==r
        assert w[i:i+k]==prefix and w[i+k:i+2*k]==[0]*k
        assert value(y[i+k:i+2*k])==r
        for p in range(b):
            assert w[i:i+k]==prefix and w[i+k]==p
            assert value(y[i:i+k])==m*value(prefix)%B
            t=reset(i+k+1)
            assert (t,y[i+k])==divmod(m*p+r,b)
            targets.add(t)
            i+=3*k+1
    assert i==len(w) and targets==set(range(m))

def tiny_count(b,m,w,y):
    # Enumerate all next-state maps. The observed trace fixes the outputs
    # on visited entries. Verify there are no unvisited entries and all
    # survivors induce exactly the real computation up to permutation.
    count=0
    for nxt in product(range(m),repeat=b*m):
        state=0
        out={}
        for p,o in zip(w,y):
            j=state*b+p
            if out.setdefault(j,o)!=o:break
            state=nxt[j]
        else:
            assert len(out)==b*m
            pair={(0,0)}
            todo=list(pair)
            for a,r in todo:
                for x in range(b):
                    t,z=divmod(m*x+r,b)
                    assert out[a*b+x]==z
                    u=(nxt[a*b+x],t)
                    if u not in pair:
                        pair.add(u)
                        todo.append(u)
            count+=1
    return count

def tests():
    from math import factorial
    for b,m in [(2,2),(2,3),(3,3),(2,4),(2,9),(2,100),(3,117),(10,9),(10,10),(10,100),(10,123),(11,171),(50,49)]:
        w=teach(b,m)
        y=output(b,m,w)
        audit(b,m,w,y)
        if (b,m) in [(2,2),(2,3),(3,3),(2,4)]:
            assert tiny_count(b,m,w,y)==factorial(m-1)
    print('Arbitrary multipliers OK, including 4 exhaustive small-machine tests')

if __name__=='__main__':
    import sys
    if len(sys.argv)==1:tests()
    else:
        from universal import show
        b,m=map(int,sys.argv[1:])
        w=teach(b,m)
        y=output(b,m,w)
        audit(b,m,w,y)
        print('base',b,'multiplier',m,'width',width(b,m)[0],'length',len(w))
        print('input ',show(w,b))
        print('output',show(y,b))
