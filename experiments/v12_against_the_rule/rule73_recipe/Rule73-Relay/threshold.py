"""Finite certificate for the length in the NEXT gap >3 at any depth.
Each vertical column contains the clock waits from T-2 to T+d+1.
"""
from collections import defaultdict
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

WORDS={0:"021200",3:"001000",5:"000220220000"}
LENGTH={0:10,3:11,5:12}
PAD={0:1,3:2,5:3}

def cost(d,r,z):
    # m is the number of matched clocks from clock 1 at time T.
    # r=m%len(WORDS[d]); z has three letters from the first mismatch.
    if d==0:
        return int(r in (0,5) or (r==1 and z[0]=='0'))
    if d==3:
        return 1 if r in (2,3) and z[0]=='2' else 2
    if r==3:
        return 3 if z[0]=='0' else (2 if z[1]=='0' else 1)
    if r==8:
        return 0 if z=='101' else 1
    if r in (4,5,7) or (r==6 and z[0]=='1'):
        return 2
    return 3

def prove(d):
    motif=WORDS[d]
    width=len(motif)
    end='121210' if d else '210121'
    k=2
    steps=k+d+1
    columns=[(c,) for c in range(3)]
    for _ in range(steps):
        columns=[x+(a,) for x in columns for a in ([x[-1]-1] if x[-1] else (1,2))]
    @lru_cache(None)
    def right(left,x):
        return [y for y in columns if all(x[i]!=0 or
                (x[i+1]==2)==((left[i]==0)^(y[i]==0)) for i in range(steps))]
    origin=tuple((i-k)%2 for i in range(steps+1))
    live={(origin,x,None,None) for x in columns if x[k]==0}
    seen={}
    answer=defaultdict(set)
    j=1
    while True:
        assert live
        state=(min(j,LENGTH[d]+1),j%width,frozenset(live))
        if state in seen:
            print('d',d,'columns',len(columns),'repeat at',seen[state],j,
                  'active',len(live),'outputs',len(answer))
            break
        seen[state]=j
        nxt=set()
        # gap a and b indicate how many clocks since the first mismatch in each row.
        for left,x,a,b in live:
            if a is None and x[k]!=int(motif[(j-1)%width]):
                if j<=LENGTH[d]:continue
                a=(0,"")
            if b is None and x[-1]!=int(end[(j-1)%6]):
                if j<=9:continue
                b=0
            following=right(left,x)
            if not following:continue
            if a is not None and b is not None and a[0]>=2:
                r=(j-a[0]-1)%width
                z=(a[1]+str(x[k]))[:3]
                delta=b-a[0]
                assert cost(d,r,z)==delta
                assert 0<=delta<=PAD[d]
                # Test all cases for both families of thresholds modulo 12.
                # For m=12q+s, H=m-delta. Values s=0,...,11 suffice.
                for s in range(r,12,width):
                    for e in (-1,0):
                        for n in (-1,0,1):
                            assert (s-delta>=12*n+e)==(s>=12*n+e+PAD[d])
                        # Raw preparation length at tau'+2, with odd start exactly when d=0.
                        peak=s-delta
                        pre=peak+int((((peak-1)%6)<3)!=(d==0))
                        # Odd start requires 12n-2 matching letters for 12n-1,
                        # and 12n for 12n. Other starts use the peak bound.
                        need=12*n+2*e if d==0 else 12*n+e+PAD[d]
                        assert (pre>=12*n+e)==(s>=need)
                answer[r,z].add(delta)
                continue
            if a is not None:
                assert a[0]<=8
                a=a[0]+1,a[1]+str(x[k])
            if b is not None:
                assert b<=8
                b+=1
            for y in following:nxt.add((x,y,a,b))
        live=nxt
        j+=1
    assert answer and all(len(v)==1 for v in answer.values())
    return answer

if __name__=='__main__':
    for d in WORDS:prove(d)

