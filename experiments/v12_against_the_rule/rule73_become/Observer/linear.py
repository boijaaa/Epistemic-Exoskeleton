"""Witnesses for any common binary filter h of degree at least two.
Bits of the odd integer h are the coefficients of h(T), T(x)_i=x_{i+1}.
The proof in linear.md holds for arbitrary degrees. This test samples all degrees 2..10.
"""
from correspondence import rule

def periodic_word(h):
    # The first d coordinates may be chosen freely. For d=2 the two possible
    # recurrences each send the prefix 10 to the next symbol 1.
    d=h.bit_length()-1
    assert d>=2 and h%2
    mask=(1<<d)-1
    seed=1 if d==2 else 5
    word=[];v=seed
    while True:
        word.append(v&1)
        v=(v>>1)|(((v&h).bit_count()&1)<<(d-1))
        if v==seed:break
        assert len(word)<=(1<<d)
    assert [word[i%len(word)] for i in range(3)]==[1,0,1]
    return word

def verify(h):
    d=h.bit_length()-1
    w=periodic_word(h)
    def diff(i):return w[i%len(w)]
    assert all(sum(((h>>j)&1)*diff(i+j) for j in range(d+1))%2==0 for i in range(len(w)))
    stop=2
    while diff(stop):stop+=1
    def cells(i,b):
        if not diff(i):return (int(i%2==0),)*2
        swap=int(b and 2<=i<stop)
        return 1-swap,swap
    def discrepancy(i,b):
        a,c=zip(cells(i-1,b),cells(i,b),cells(i+1,b))
        return rule(*a)^rule(*c)
    for b in (0,1):
        for i in range(-1,stop+2):
            a,c=zip(cells(i-1,b),cells(i,b),cells(i+1,b))
            if i%2:
                for x in [a,c]:assert x[1]<=x[0]*x[2]
            assert a[1]^c[1]==diff(i)
    assert discrepancy(1,0)==1 and discrepancy(1,1)==0
    # Difference of discrepancies is 0 left of position 1 and 1 there.
    # h applied to this difference is 1 at 1-d by its leading coefficient.
    result=[sum(((h>>j)&1)*discrepancy(1-d+j,b) for j in range(d+1))%2 for b in (0,1)]
    assert sum(result)==1
    return len(w),stop-2

if __name__=='__main__':
    for d in range(2,11):
        cases=[verify(h) for h in range((1<<d)+1,1<<(d+1),2)]
        print('degree',d,'masks',len(cases),'max period',max(a for a,b in cases))

def no_parity():
    x=lambda i:int(i==0)
    y=lambda i:1-x(i+1)
    def step(w,i):return rule(w(i-1),w(i),w(i+1))
    for i in range(-5,6):
        assert (y(i)^y(i+1))==(x(i+1)^x(i+2))
        assert (step(y,i)^step(x,i+1))==int(i!=-1)
    print('Parity-free update obstruction verified')

if __name__=='__main__':no_parity()
