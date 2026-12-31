"""Shortest unit flows on the reflected clock ring. No external modules."""
def hit(b,n,sign,stop):
    # Index 0 origin, ... b mirror axis (period 2b clocks).
    # Outside the sound horizon these are only tests on the ring.
    mask=(1<<(b+1))-1
    a=mask-1;v=1
    past=[]
    reached={}
    for t in range(stop+3*n+1):
        if (a,v) in reached:
            stop=min(stop,t-1)
        if t>stop+3*n:return None
        reached.setdefault((a,v),t)
        j=a&(a>>1)
        past.append(j)
        if t>=3*n:
            start=t-3*n
            T=start if sign>0 else t
            if all((past[T+sign*3*i]>>i)&1 for i in range(n+1)):
                return start
        left=(a<<1)|((a>>1)&1)
        right=(a>>1)|((a<<1)&(1<<b))
        a,v=v,(~(v|(a&(left^right))))&mask
    return None

def cutoff(b,n,sign):
    return 4*b-(5 if sign>0 else 3)*n-3

if __name__=="__main__":
    for sign in (1,-1):
        print('out' if sign==1 else 'in')
        for n in range(1,10):
            good=[];bad=[]
            for b in range(n+1,121):
                t=hit(b,n,sign,cutoff(b,n,sign)) if cutoff(b,n,sign)>=0 else None
                if t is not None:good.append((b,t))
                if not bad:
                    s=hit(b,n,sign,30000)
                    if s is not None and s>cutoff(b,n,sign):bad.append((b,s))
            print(n,'first certified',good[:1],'outside causal budget',bad)
