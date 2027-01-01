from itertools import product

def step(s):
    a,b,c=s
    return (1-a, b-1 if b else 1+int((a==0)^(c==0)), c-1 if c else 1+int(b==0))

cycles=set()
for s in product(range(2),range(3),range(3)):
    seen=[]
    while s not in seen:
        seen.append(s)
        s=step(s)
    c=seen[seen.index(s):]
    cycles.add(min(tuple(c[k:]+c[:k]) for k in range(len(c))))
expected={('010','101'),('000','112','001','120','011','100','022','111')}
found={tuple(''.join(map(str,s)) for s in c) for c in cycles}
if found!=expected: raise RuntimeError(found)
for c in sorted(found):print(*c)
