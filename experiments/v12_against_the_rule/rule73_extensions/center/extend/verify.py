"""Verify SCC exclusions and summarize the remaining center candidates."""
from collections import Counter
import csv
from math import gcd, lcm
from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import sys

here=Path(__file__).resolve().parent
table=Path(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1]!='--summary' else here.parent/'cases.csv'
assert __debug__
with table.open(encoding='utf-8') as f:
    rows=list(csv.DictReader(f))
amb=[r for r in rows if r['status']=='ambiguous']
words=[r['first_clock'] for r in amb]
assert len(set(words))==len(words)==5482
for r in amb:
    x=r['first_clock']
    q=int(r['least_period'])
    assert len(x)==lcm(q,2)
    assert q==next(i for i in range(1,len(x)+1) if x[i:]+x[:i]==x)
    for i,b in enumerate(x):
        if b=='1':
            assert x[(i+1)%len(x)]=='0'
            assert x[(i+2)%len(x)]!=x[(i+3)%len(x)]
scan=(here/'scan.csv').read_text()
if '--summary' not in sys.argv:
    with TemporaryDirectory() as d:
        exe=Path(d)/'extend'
        run(['g++','-O3','-std=c++17',str(here/'extend.cpp'),'-o',str(exe)],check=True)
        raw=run([str(exe)],check=True,input=''.join(x+'\n' for x in words),text=True,stdout=PIPE).stdout
        assert raw==scan
entries=[line.split(',') for line in scan.splitlines()]
assert [x[0] for x in entries]==words
print('SCC classifications',dict(Counter(x[1] for x in entries)))
excluded={x[0] for x in entries if x[1]=='empty'}
print('Maximum width used in exclusions',max(int(x[3]) for x in entries if x[1]=='empty'))
remaining=[]
for r in amb:
    x=r['first_clock']
    if x in excluded:continue
    q=int(r['least_period'])
    d=lcm(28,q//gcd(q,2))
    f=x[1::2].count('1')*(2*d//len(x))%2
    remaining.append((q,x,d,f))
print('Totals including prior results and advance/')
print('Excluded',836660-len(remaining),'Remaining',len(remaining))
print('Remaining by least period',sorted(Counter(q for q,x,d,f in remaining).items()))
print('Remaining with stronger parity condition',sum(f for q,x,d,f in remaining))
print('p,before_parity,removed_by_parity,remaining')
for p in range(504,1009,28):
    old=[(q,x,d,f) for q,x,d,f in remaining if p%d==0]
    new=[(q,x,d,f) for q,x,d,f in old if p%(d*(1+f))==0]
    assert new==[(q,x,d,f) for q,x,d,f in old if (x*(2*p//len(x)))[1::2].count('1')%2==0]
    print(p,len(old),len(old)-len(new),len(new),sep=',')
