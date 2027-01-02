"""Compare L5, L6, L7 for all 3950 different systems, checking the L7 count
against the independent run of extend.cpp on extra.txt.
"""
from pathlib import Path
from collections import Counter

def load(paths,cases):
    result={}
    for path in paths:
        for line in path.read_text().splitlines():
            a=line.split()
            i=int(a[0])
            assert i not in result and i in range(1,cases+1)
            assert len(a)==15 and a[3::4]==['q5','q6','q7']
            entries=[tuple(map(int,a[j:j+3])) for j in [4,8,12]]
            assert entries[0][0]>=entries[1][0]>=entries[2][0]>=0
            assert all(0<=x<4095 and 0<=y<4095 and bool(x)==bool(y) for n,x,y in entries)
            assert not entries[2][0] or entries[2][1]
            result[i]=entries
    assert len(result)==cases
    return result

assert Path('extra.txt').read_bytes()==Path('../extra.txt').read_bytes()
assert 'union 3950' in Path('distinct.log').read_text()
assert 'in older 3204 0' in Path('distinct.log').read_text()
A=load(sorted(Path().glob('additional*.log')),3204)
B=load(sorted(Path().glob('newJ*.log')),746)
ind={}
for f in Path('..').glob('extra*.log'):
    for line in f.read_text().splitlines():
        t=line.split()
        if t[0]=='Core':
            i=int(t[1]);assert i not in ind;ind[i]=int(t[5])
assert ind=={i:z[-1][0]for i,z in A.items()}
keys={('extra',i):z for i,z in A.items()}
keys.update({('sample',i):z for i,z in B.items()})
print('Systems',len(keys))
for q in range(3):
    t=[a[q] for a in keys.values()]
    bad=[i for i,a in keys.items() if a[q][0] and not a[q][1]]
    empty=sum(not v for v,x,y in t)
    print('q',5+q,'empty',empty,'covered (nonempty)',len(t)-empty-len(bad),
          'uncovered',len(bad),'total rows',sum(v for v,x,y in t),'max',max(v for v,x,y in t))
    if bad:print('uncovered systems',sorted(bad))
for i in range(2):print('L'+str(i+5)+' strictly larger than L'+str(i+6),sum(z[i][0]>z[i+1][0] for z in keys.values()))
allrows=[]
for f in ['extra.txt','sample.txt']:
    allrows+=Path(f).read_text().strip().split('\n\n')
print('Number of perfect matchings and frequencies',sorted(Counter(sum(all(len(b)==2 for b in row.split()) for row in s.splitlines()[1:]) for s in allrows).items()))
