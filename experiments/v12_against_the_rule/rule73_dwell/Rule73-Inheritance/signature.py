"""Check how much of the source split a surviving periodic tail could retain."""
from pathlib import Path
z=Path('words.bin').read_bytes()
y=z.translate(bytes(48+(i&1)for i in range(256))).decode()
V=y[534350:534350+254]
def closest(w,b):
    p=len(w)
    return max(k for k in range(255) if V[254-k:]+b in w*(2+254//p))
def check(q,w):
    u=closest(w,'0');v=closest(w,'1')
    print(q,len(w),min(u,v),u,v,w)
    return min(u,v)
S=[]
for f in ['hard72.out','extra.out']:
    for line in Path(f).read_text().splitlines():
        w,d,_=line.split()
        if int(d)<0:S.append(check(len(w),w))
print('overall',max(S),'signature',V[-max(S)-1:])
import ast
A=[]
for l in Path('periodic.txt').read_text().splitlines():
    if '[' in l and not l.startswith('sizes'):
        for w in ast.literal_eval(l[l.index('['):]):A.append(check('short',w))
print('short',max(A),'signature',V[-max(A)-1:])
def remaining():
    for f in ['hard72.out','extra.out']:
        for line in Path(f).read_text().splitlines():
            w,d,_=line.split()
            if int(d)<0:yield w
    for l in Path('periodic.txt').read_text().splitlines():
        if '[' in l and not l.startswith('sizes'):
            yield from ast.literal_eval(l[l.index('['):])
tails=set(remaining())
for d in range(1,80):
    cand={V[i:i+d]for i in range(255-d)}
    diff=cand-{(s*(2+d//len(s)))[i:i+d] for s in tails for i in range(len(s))}
    if diff:
        for u in sorted(diff):
            p=-1;n=0;last=None
            while True:
                p=y.find(u,p+1)
                if p<0:break
                n+=1;last=p
            print('absent',d,u,'V index',V.index(u),'total',n,'last',last)
        break
for b in '01':
    for d in range(1,100):
        u=V[-d:]+b
        if not any(u in s*(2+d//len(s))for s in tails):
            print('absent flank',d,b,u);break
from itertools import combinations
for d in range(1,21):
    allv=sorted(set(V[i:i+d] for i in range(len(V)+1-d)))
    occur={s:{(s*(2+d//len(s)))[i:i+d] for i in range(len(s))}for s in tails}
    if any(u.issuperset(allv)for u in occur.values()):continue
    for r in range(2,len(allv)+1):
        ans=next((p for p in combinations(allv,r)if not any(u.issuperset(p)for u in occur.values())),None)
        if ans:break
    print('shortest set',d,r,ans)
    for pat in ans:
        pos=[];i=-1
        while True:
            i=y.find(pat,i+1)
            if i<0:break
            pos.append(i)
        print(pat,V.index(pat),len(pos),pos[0],pos[-1],max(b-a for a,b in zip(pos,pos[1:])))
    break
