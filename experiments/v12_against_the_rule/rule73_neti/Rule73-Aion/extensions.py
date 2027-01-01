"""For the two actual W107 contexts, verify paired artificial extensions."""
import certify as c
c.STEPS=182
c.CONE=547
for row,upper,flips in zip(open('record.txt'),[173,159],[[122,126],[131]]):
    m,x=row.split()
    x=int(x,16)
    result=c.prove(x,upper,18,False)
    assert result is not None
    y=x^sum(1<<(v-1) for v in flips)
    assert c.admissible(y,512)
    alt=c.prove(y,512,18,False)
    assert alt is not None
    A,B=result[0],alt[0]
    assert A[:182]==B[:182] and A[182]!=B[182]
    print('sample',m,'sufficient width',upper,'flips',flips,'match',flips[0]-1,'first y difference',182)
