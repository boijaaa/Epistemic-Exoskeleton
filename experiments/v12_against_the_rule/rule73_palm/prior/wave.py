"""Left-moving front in a run of odd firings. Verify the finite induction table."""
def digit(a,r):
    if r<2:return r
    return int(('100221','221100')[a][(r-2)%6])
def op(left,x,right):
    if x==2:return 0
    if x==1:return 1+((left==1)^(right==1))
    return int((left==0)^(right==0))
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for a in [0,1]:
        print("front",a,''.join(str(digit(a,r)) for r in range(15)))
        for r in range(2,11):
            assert op(*(digit(a,i) for i in range(r-2,r+1)))==digit(1-a,r)
        for r in range(3,11):
            s={0,1,2}
            for j in range(3):
                b=(a+j)%2
                s={op(digit(b,r-2),digit(b,r-1),v) for v in s}
                if len(s)==1:break
            assert s=={digit(1-b,r)}
            print('phase',a,'r',r,'steps',j+1)
    assert {op(0,1,x) for x in range(3)}=={1,2}
