"""No uniform n-cell block code from Rule 73 to Rule 73, even on the seed.
All coordinates start at zero. No input, no third-party modules, no -O.
The unbounded part is proved by the induction in selfscale.md.
"""
from itertools import product

def f(a, b, c):
    return int((a,b,c) in ((0,0,0),(0,1,1),(1,1,0)))

def front_step(x, outside):
    # Entry d moves from position t-d to t+1-d.
    row = [outside, outside] + list(x)
    return tuple(f(row[j+2], row[j+1], row[j]) for j in range(len(x)))

def front(t, background=0, width=14):
    # Starting row has exactly one pixel opposite the uniform exterior.
    x = (1-background,) + (background,)*(width-1)
    for s in range(t):
        x = front_step(x,(s+background)%2)
    return x

W = tuple(map(int,'111010100000'))
def Y(t,d):
    return W[(d+10+3*t)%12]

def induction():
    for i in range(12):
        assert W[(i+3)%12] == f(W[i],W[i-1],W[i-2])
    expected = ('0001','1010','0000','1011')
    for t in range(1,6):
        x = front(t,0,4)
        assert ''.join(map(str,x)) == expected[(t-1)%4]
        assert x[2:]==(Y(t,2),Y(t,3))
    starts = [i for i in range(12) if (W[i],W[(i+1)%12])==(1,0)]
    assert starts==[2,4,6] and {i%3 for i in starts}=={0,1,2}
    for s in range(4):
        for d in range(12):
            assert any((Y(t,d-2),Y(t,d-1))==(1,0) for t in range(s,s+4))
    assert f(0,0,1)==f(1,0,1)==0
    print('Inductive band: t>=1 and 2<=d and t>=4*d-11 => X(t,d)=Y(t,d).')
    for bg,k in ((0,57),(1,56)):
        x=front(k,bg)
        assert (x[1],x[13])==(0,1)
        print('Coarse initial background',bg,'time',k,'prefix',''.join(map(str,x)))
    # If the initial row collapses, both coarse rows are uniform and opposite.
    assert f(0,0,0)==1 and f(1,1,1)==0
    assert 5+3*56==2+3*57
    assert 56==4*14

def finite_demo(n):
    # Directly compare the witness blocks for every alignment, at this n.
    x,y=(front(n*k,0,14*n) for k in (56,57))
    for j in range(n):
        def around(src,D,h):
            return src[n*(D-1)+h+1:n*D+h+1]
        h=max(j,n-1-j)
        assert h>=1
        for a in (x,y):
            assert len(around(a,1,h))==n
            assert around(a,1,h)==around(a,13,h)
        assert around(x,5,j)==around(y,2,j)
    print('Direct witnesses, width',n,'all',n,'alignments checked.')

if __name__=='__main__':
    induction()
    for n in (2,3,4,5,6,7,8,11,12,13,24): finite_demo(n)
