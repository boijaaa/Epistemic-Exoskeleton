"""Finite checks for the first mismatch formula. No orbit or external libraries."""
from itertools import product
from collections import defaultdict
A,B="001000","211120"
# Each entry is (J-6m, wait at J, k-9m). The index is L modulo six.
table={
 A:[{'1':(-1,1,-4),'2':(-1,1,-4)}, {'1':(0,0,-3),'2':(0,0,-3)},
    {'0':(0,2,-2),'2':(2,0,0)}, {'1':(2,0,0),'2':(3,1,2)},
    {'1':(3,1,2),'2':(3,1,2)}, {'1':(4,0,3),'2':(4,0,3)}],
 B:[{'0':(-2,2,-5),'1':(0,0,-3)}, {'2':(0,2,-2)},
    {'2':(2,0,0)}, {'2':(2,2,1)}, {'1':(3,1,2)}, {'1':(4,2,4)}]}
def step(row,odd):
    return ''.join(str(int(z)-1 if z!='0' else 1+int((row[i-1]=='0' if i else odd)^(row[i+1]=='0')))
                   for i,z in enumerate(row[:-1]))
def check():
    # The first 9 waits determine the observed 17 bits of r1.
    # r_i(t+2) needs r_{i+-1}(t) but not r_{i+-1}(t+1).
    options=defaultdict(set)
    for u in product('012',repeat=9):
        w=''.join(u)
        p=step(w,False)[:6]
        b=[[0]+[int(v=='0') for v in w],[1]+[int(v=='1') for v in w]]
        for t in range(15):
            a,c=b[t:t+2]
            b.append([t%2]+[int(not(c[i] or (a[i] and (a[i-1]^a[i+1])))) for i in range(1,len(a)-1)])
        if b[3][1] and b[6][1]:
            k=next((j for j in range(5) if not b[8+2*j][1]),5)
            options[k].add(p)
    print('base 3^9',len(options[5]),sorted(options[5]))
    assert options[5]=={A,B}
    # Check all proposed B exclusions without relying on the symbolic argument.
    # Predecessor immediately before tail starts has wait 1 (maps to zero).
    poss=set()
    for u in product('012',repeat=7):
        p=step(''.join(u),False)
        for i,z in enumerate(p):
            if B[i]!=z:
                poss.add((i,z));break
    assert poss=={(r,d) for r in range(6) for d in table[B][r]}
    n=0
    for p in (A,B):
        for r,entries in enumerate(table[p]):
            if p==A:assert set(entries)==set("012")-{p[r]}
            for d,(j,z,f) in entries.items():
                for suffix in product('012',repeat=5):
                    v=p+p[:r]+d+''.join(suffix)
                    for time in range(5):
                        if time==2:assert v[0]=='0'
                        if time==3:assert v[0]=='2'
                        v=step(v,time%2==0)
                    i=next(i for i,c in enumerate(v) if c!='01'[i%2])
                    J=i+1
                    assert J==6+j and v[i]==str(z)
                    delay={(1,1):3,(0,0):2,(0,2):4}[J%2,z]
                    first_miss=delay+3*(J-2)
                    assert first_miss==2*(9+f)+2
                    n+=1
                print(p,r,d,j,z,f)
    print('validated tails',n)
if __name__=='__main__':check()
