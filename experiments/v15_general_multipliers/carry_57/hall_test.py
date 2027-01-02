"""Arithmetic checks of the Hall inequalities in the paper. Python 3.10+."""
if not __debug__: raise RuntimeError('Assertions must be enabled')

def E(l,w):
    i=min((l-1).bit_length(),w)
    return i*l-(1<<i)+1

def verify(k,q):
    m=2*k
    b=k*q
    assert not b%2
    n=b//2
    i=(k-1).bit_length()
    D=E(k,b)-k
    extra=0 if q%2 else k-i
    count=0
    for r in sorted({0,extra}):
        spread=(2*k-1+D+r)//(2*k-2)
        assert spread<n
        for s in range(1,m):
            t=m-s
            # two independent lower bounds for the available slots of S
            need=D+r+(1 if t>=2 else spread)
            if t>=2:
                need=min(need,(i-1)*((s+1)//2)+r)
            if not q%2:
                gain=E(k,q*s//2)
            elif t==1:
                gain=E(k,b-q//2)-k//2
            else:
                # Each allowed size is at least floor(q/2)*s.
                # E is concave, so the minimum is attained at an endpoint.
                a=max((q//2)*s,q*s-b+1)
                gain=E(k//2,a)+E(k//2,q*s-a)
            assert gain>=need,(k,q,r,s,gain,need)
            count+=1
    return count

print('Numerical Hall inequalities, k=4..256, q=2..16, even b')
print('Cases with extremal slack:',sum(verify(k,q) for k in range(4,257)
    for q in range(2,17) if k*q%2==0))
for k in range(4,11):
    for q in range(2,10):
        if k*q%2:continue
        b=k*q
        T=[[((2*k*p+r)//b) for p in range(b)]for r in range(2*k)]
        assert all(T[j]==T[0] and T[j+k]==T[k] for j in range(k))
        if not q%2:assert T[0]==T[k]
        for r in range(2*k):
            w=[{p for p in range(b) if row[p]==r} for row in (T[0],T[k])]
            assert len(w[0])+len(w[1])==q
            assert min(map(len,w))>=q//2 and len(w[0]&w[1])==q//2
print('PASS. Direct digit preimages, k=4..10, q=2..9, even b.')
