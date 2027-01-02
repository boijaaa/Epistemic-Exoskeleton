from pathlib import Path
from collections import Counter
raw=[s.split() for s in Path('test10.log').read_text().splitlines()]
a=[list(map(int,l[0:-2:2]))for l in raw]
assert [r[0]for r in a]==list(range(1,450))
for i in range(4):
 z=[r for r in a if r[1]==i]
 print('perfect rows', i, 'n',len(z),'uncovered',sum(not r[6] and r[2]>0 for r in z),'completed',sum(r[5]>0 for r in z))
print('vertices,edges,triangles,completions',[sum(q)for q in zip(*a)][2:6])
assert not any(not r[2]for r in a)
assert sum(r[5]>0 for r in a)==77
print('partial lifts from base 10')
for t in ('main10','six10','splitfull','six120','six121','extend6'):
 print(t,Path(t+'.log').read_text().splitlines()[-1])
w=[list(map(int,s.split()[0:-2:2])) for s in Path('check12.log').read_text().splitlines()]
assert [r[0]for r in w]==list(range(1,len(w)+1))
assert all((not r[2] or r[3]>0) for r in w)
assert int(Path('extend6.log').read_text().splitlines()[-1].split()[-3])==len(w)
print('12 systems',len(w), 'empty',sum(r[2]==0 for r in w),'extensions', sum(r[2]for r in w),'matching distribution',Counter(r[1]for r in w))
print(Path('defects.log').read_text().splitlines()[-1])
assert len(Path('classes10.txt').read_text().strip().split('\n\n'))==454
z=[list(map(int,s.split()[0:-2:2])) for s in Path('walkcheck.log').read_text().splitlines()]
assert [r[0]for r in z]==list(range(1,88))
assert all((not r[2] or r[3]>0) for r in z)
print('Closure, systems',len(z), 'empty',sum(r[2]==0 for r in z),'extensions', sum(r[2]for r in z),'matching distribution',Counter(r[1]for r in z))
