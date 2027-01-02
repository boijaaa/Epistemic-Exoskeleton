"""For the four failed triangles count every normalized solution for all subsets."""
from itertools import combinations
from pathlib import Path

def counts(rows):
    k=len(rows)
    cols=len(sum(rows,[]))+10*k
    cover=[0]*cols
    incidence=[]
    labels=[]
    d=0
    for i,row in enumerate(rows):
        assert sorted(''.join(row))==list('0123456789')
        for g in row:
            for c in ([i] if '0' in g else range(k)):
                mask=(1<<(k*10+d))|sum(1<<(int(x)*k+c)for x in g)
                incidence.append(mask)
                labels.append((d,c))
            d+=1
    def parts(mask):
        while mask:
            yield (mask&-mask).bit_length()-1
            mask&=mask-1
    for j,mask in enumerate(incidence):
        for x in parts(mask):cover[x]|=1<<j
    ban=[]
    for mask in incidence:
        s=0
        for x in parts(mask):s|=cover[x]
        ban.append(s)
    current=[-1]*d
    def dfs(rem,avail):
        if not rem:
            yield tuple(current)
            return
        best=k+1
        for c in parts(rem):
            L=avail&cover[c]
            n=L.bit_count()
            if not n:return
            if n<best:
                opts=L;best=n
                if n==1:break
        for j in parts(opts):
            a,v=labels[j];current[a]=v
            yield from dfs(rem^incidence[j],avail&~ban[j])
    return list(dfs((1<<cols)-1,(1<<len(incidence))-1))

a=Path('defects.log').read_text().strip().split('\n\n')
for system in a[:-1]:
    data=system.splitlines()
    rows=[s.split()for s in data[1:]]
    assert len(rows)==10
    size9=[len(counts(rows[:i]+rows[i+1:]))for i in range(10)]
    assert size9[-3:]==[1,1,1]
    z=counts(rows);assert len(z)>1
    print(data[0],len(z),'namings, omit each row:',size9)
    for q in z[:5]:
        print(' '.join(''.join(str(v)for v in q[i:min(i+(5 if i<35 else 4),47)])for i in (0,5,10,15,20,25,30,35,39,43)))
