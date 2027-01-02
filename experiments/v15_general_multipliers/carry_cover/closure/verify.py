from pathlib import Path
from collections import Counter
root=Path(__file__).parent
if not __debug__: raise RuntimeError("Assertions must be enabled")
def read(path):
    for text in (root/path).read_text().strip().split('\n\n'):
        first,*rows=text.splitlines()
        assert first.startswith('#') and len(rows)==7
        h=[]
        for row in rows:
            a=row.split()
            assert len(a)==6 and '0' in a[0] and sorted(''.join(a))==list('0123456789AB')
            h.append(tuple(sum(1<<int(c,12) for c in v) for v in a))
        yield tuple(h)
base=list(read('baseline.txt'))
new=list(read('new.txt'))
lines=(root/'test.log').read_text().splitlines()
assert len(base)==3969 and len(new)==len(lines)
assert new==sorted(set(new)) and set(new).isdisjoint(base)
stats=Counter()
extra=Counter()
empty=Counter()
for i,(H,l) in enumerate(zip(new,lines),1):
    row,pm,sing,possible,ok,a,b=map(int,l.split())
    assert row==i
    assert pm==sum(all(x.bit_count()==2 for x in r) for r in H)
    assert sing==sum(x.bit_count()==1 for r in H for x in r)
    assert 0<=ok<=possible<=1379400
    if ok:assert 0<a<4095 and 0<b<4095
    else:assert a==b==0
    stats[pm]+=1;extra[pm]+=ok;empty[pm]+=ok==0
print('Perfect rows | new systems | no extension | nonempty covered | extensions')
for p in sorted(stats): print(p,stats[p],empty[p],stats[p]-empty[p],extra[p])
print('Total',len(new),sum(empty.values()),len(new)-sum(empty.values()),sum(extra.values()))
print('Initial',len(base),'Closure',len(base)+len(new))
