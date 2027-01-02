from collections import Counter
from pathlib import Path
cases=Path('sample.txt').read_text().strip().split('\n\n')
assert len(cases)==746
repeats={int(a.split()[1]) for a in Path('distinct.log').read_text().splitlines()if a.startswith('repeat ')}
d={}
for f in ['newJ0.log','newJ1.log']:
 for l in Path(f).read_text().splitlines():
    v=l.split()
    i=int(v[0])
    assert i not in d
    ns=[tuple(map(int,v[j:j+3]))for j in (4,8,12)]
    a,b,c=[r[0]for r in ns]
    assert a>=b>=c and all((not n or x*y>0) for n,x,y in ns)
    d[i]=a,b,c
assert set(d)==set(range(1,len(cases)+1))
for title,indices in [('all',set(d)),('new',set(d)-repeats)]:
  print(title,len(indices))
  print('matching',Counter(sum(all(len(b)==2 for b in l.split()) for l in cases[i-1].splitlines()[1:]) for i in indices))
  for q in range(3):
    n=[d[i][q] for i in indices]
    print('q',5+q, 'empty',n.count(0),'total',sum(n),'max',max(n))
  print('differences',sum(d[i][0]!=d[i][1]for i in indices),sum(d[i][1]!=d[i][2]for i in indices))
print({i:(d[i],i in repeats)for i in [5,7,202,585,721]})
