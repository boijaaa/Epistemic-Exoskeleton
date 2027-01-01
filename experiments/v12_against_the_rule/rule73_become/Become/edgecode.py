from itertools import combinations
from worker import step, pack, initial, W

def audit():
    diffs=set()
    pairs=0
    longest=(0,0)
    collisions={i:[] for i in range(1,7)}
    for r in range(256):
        if r==73:continue
        s=t=initial
        for i in range(1,8):
            s,t=step(s,r),step(t,73)
            if i<7 and s==t:collisions[i].append(r)
        seen=set()
        while (s,t) not in seen:
            seen.add((s,t))
            diffs.add(pack(s)^pack(t))
            assert s!=t,(r,len(seen)+6)
            s,t=step(s,r),step(t,73)
        pairs+=len(seen)
        longest=max(longest,(len(seen),r))
    print('Earlier ties (up to 6 examples each):',[(i,len(v),v[:6]) for i,v in collisions.items()])
    print('Compared rules 255; product states from h=7',pairs,'max per pair,rule',longest,'differences',len(diffs))
    minimal=[]
    for d in sorted(diffs,key=lambda x:(x.bit_count(),x)):
        if not any((a&d)==a for a in minimal):minimal.append(d)
    print('Minimal constraints',len(minimal))
    for j in range(1,2*W+2):
        good=[]
        for indices in combinations(range(2*W+1),j):
            m=sum(1<<i for i in indices)
            if all(m&a for a in minimal):good.append(indices)
        if good:
            from worker import positions
            assert positions in good
            print('min fixed positions',j,'ways',len(good),'first',good[:3])
            return good[0]
if __name__=='__main__':audit()
