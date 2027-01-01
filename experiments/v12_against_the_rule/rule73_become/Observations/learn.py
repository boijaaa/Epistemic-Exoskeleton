"""Refine the sensor set with conflicting observations, then freeze and test."""
from itertools import product
def F(a,b,c): return 73>>(4*a+2*b+c)&1
def step(w): return [F(*z) for z in zip(w,w[1:],w[2:])]
def item(v):
    c=step(v)
    return sum(a<<i for i,a in enumerate(c[:2]+list(v))), F(*c)
names=['L','C','old-2','old-1','old0','old+1','old+2']
def show(m):return ','.join(v for i,v in enumerate(names) if (m>>i)&1) or 'none'
def filt(data):
    choices=sorted(range(128),key=lambda m:(m.bit_count(),m))
    turns=0
    while True:
        opt=choices[0];seen={}
        for x,y,t,i in data:
            if x&opt in seen and seen[x&opt][1]!=y:
                diff=x^seen[x&opt][0]
                turns+=1
                print('round',turns,show(opt),'witnesses',seen[x&opt][2:],(t,i),'different sensors',show(diff))
                choices=[m for m in choices if m&diff];break
            seen[x&opt]=(x,y,t,i)
        else:break
    print('optimal',show(opt),'all minima',[show(v) for v in choices if v.bit_count()==opt.bit_count() and all(len({y for x,y,t,i in data if (x&v)==k})<=1 for k in {x&v for x,y,t,i in data})])
    return opt,{k:v[1] for k,v in seen.items()}
from collections import defaultdict
left=defaultdict(lambda:[0,0])
a=[0]*100+[1]+[0]*100; train=[]
for t in range(1,65):
    now=[t%2]+step(a)+[t%2]
    for i in range(-t,t+1):
        x,y=item(a[i+98:i+103]);train.append((x,y,t,i))
        for k in range(1,21):left[tuple(now[i+101-k:i+101])][y]+=1
    a=now
opt,answer=filt(train)
print('frozen table',show(opt),'size',len(answer))
for q,y in sorted(answer.items()):print(''.join(str(q>>i&1) for i in range(7) if opt>>i&1),y)
for mode in ('all','S','two_steps'):
    yes=no=miss=0
    for v in product([0,1],repeat=7 if mode=='two_steps' else 5):
        if mode=='S' and not any(all(v[i]<=v[j] for i in range(p,5,2) for j in (i-1,i+1) if 0<=j<5) for p in [0,1]):continue
        x,y=item(step(v) if mode=='two_steps' else v)
        k=x&opt
        if k not in answer:miss+=1
        elif answer[k]!=y:no+=1
        else:yes+=1
    print(mode,'correct',yes,'wrong',no,'unseen',miss)
for line in open('past.txt'):
    t,u=line.split(); t=int(t);u=list(map(int,u))
    if t<65536:continue
    same=dict((int(t0),w) for t0,w in map(str.split,open('rows.txt')))[t]
    assert ''.join(map(str,step(u)))==same
    errs=miss=failed=0;nn=defaultdict(lambda:[0,0])
    for i in range(19,len(same)-1):
        x,y=item(u[i-1:i+4])
        w=tuple(map(int,same[i-19:i+1]));nn[(w,i%2)][y]+=1
        for depth in range(1,21):
            v=left.get(w[-depth:])
            if not v:break
            prediction=int(v[1]>v[0])
            if not min(v):break
        failed+=prediction!=y
        k=x&opt
        if k not in answer:miss+=1
        elif answer[k]!=y:errs+=1
    print(t,'total',len(same)-20,'errors',errs,'unknown',miss,'left-tree errors',failed,'best possible for 20+parity',sum(min(v) for v in nn.values()))
