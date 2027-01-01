"""Direct Rule 73 computation for the finite end of the theorem."""
from bisect import bisect_left
def rows(steps):
    # Horizon has a buffer much larger than the finite dependence cone.
    mid=steps+10
    mask=(1<<(2*mid+1))-1
    x=1<<mid
    for t in range(steps+1):
        yield tuple(1-((x>>(mid+2*j))&1) for j in range(4))
        l,r=x<<1,x>>1
        x=(~(l|x|r)|(x&(l^r)))&mask

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    f=list(rows(1500))
    def J(i,t):
        return f[t][i]&f[t][i+1]
    starts=[]
    for s in range(len(f)-6):
        motif=J(0,s+6) and J(1,s+3) and (J(0,s) or J(2,s))
        assert motif==((s+3)%2==0 and J(1,s+3))
        if motif: starts.append(s)
    print("First 15 starting times:",starts[:15])
    print("Incoming only, bounce only or both:",[(s,J(2,s),J(0,s)) for s in starts[:15]])
    failures=[]
    for a in range(1,401):
        s=starts[bisect_left(starts,a)]
        if s+6>2*a:failures.append(a)
    print("Failed a for 1 through 400:",failures)
    print("First uniform threshold:",1+max(failures))
    assert failures==[1,2,3,4,5,6,8,9,14,15]
    assert starts[:3]==[7,13,25]
    assert all(J(2,s)+J(0,s)==1 for s in starts)
    for a in (15,16):
        s=starts[bisect_left(starts,a)]
        print("a =",a,"first triple",s,s+3,s+6,"fits",s+6<=2*a)
    for P,Q in zip([-3]+starts,starts):
        P+=3
        Q+=3
        E=next(t for t in range(P+4,Q+1,2) if f[t][1])
        k=(E-P-4)//2
        h=(Q-E)//2+1
        assert k>=1 and h>=1 and (k<4 or h<=3)
        if k>=4:
            assert Q+3<=11*max(4,(P+6)//7)+10
        else:
            assert Q+3<=13*max(4,(P+12)//7)+2
    print('Complete intervals checked',len(starts))
