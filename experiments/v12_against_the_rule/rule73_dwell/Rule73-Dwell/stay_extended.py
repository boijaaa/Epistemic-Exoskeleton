"""Run python3 stay_extended.py path/to/words.bin with stay.cpp beside this file.
Requires Python 3.10+, NumPy and g++. Disable Python optimization."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
from itertools import product
from collections import Counter
import sys
import numpy as np
if not __debug__:raise RuntimeError('Do not use -O')
y=np.fromfile(sys.argv[1],'B')&1
ones=np.flatnonzero(y)
gaps=np.diff(ones)
assert set(gaps)=={2,3}
starts=np.flatnonzero(gaps==2)
r=np.diff(starts)-1
assert len(r)==594210 and min(r)==1 and max(r)==7
s=''.join(map(str,r))
obs={k:Counter(s[i:i+k]for i in range(len(s)-k+1))for k in range(1,4)}
assert len(obs[2])==47 and len(obs[3])==251
missing={'172','257','275','335','375','537','542','575','675','737','754','775','777'}
with TemporaryDirectory() as t:
    exe=str(Path(t)/'stay')
    run(['g++','-O3','-std=c++17',str(Path(__file__).with_name('stay.cpp')),'-o',exe],check=True)
    for n in [22,32,46]:
        A=set(check_output([exe,str(n),'3'],text=True).split())
        for k in range(1,4):assert set(obs[k])<=A
        pairs={w for w in A if len(w)==2}
        triples={w for w in A if len(w)==3}
        assert pairs==set(obs[2])
        assert {a+b for a,b in product('1234567',repeat=2)}-pairs=={'61','71'}
        print('width',n,'pairs',len(pairs),'triples',len(triples))
        if n>=32:assert not A & {'12345','12347','1234567'}
        if n==46:assert triples-set(obs[3])==missing
assert s.count('124567')==3
assert {w for w in triples if w[1:]=='51'}=={'351'}
assert {w for w in triples if w[:2]=='51'}=={'511','512'}
print('Unsettled triples after width 46:',sorted(missing))
for direction in (1,-1):
    stops=np.flatnonzero(np.diff(r)*direction<=0)+1
    ends=np.r_[0,stops,len(r)]
    sizes=np.diff(ends)
    assert max(sizes)==6
    for i in ends[:-1][sizes==6]:
        a=int(ones[starts[i]]); b=int(ones[starts[i+6]])
        print('r',s[i:i+6],'index',i,'start m',a,'final 101 starts m',b)
D=np.diff(r)
emp=Counter(zip(D[:-1],D[1:]))
upper={(int(w[1])-int(w[0]),int(w[2])-int(w[1])) for w in triples}
assert len(emp)==95 and not emp.keys()-upper and upper-emp.keys()=={(6,-5)}
assert set(D)==set(range(-5,7))
print('Consecutive differences',len(emp),len(upper),'unresolved',upper-emp.keys())
print('Differences counts -5 to 6',[int((D==i).sum()) for i in range(-5,7)])
for a in [-5,6]:
    print('After',a, sorted(b for x,b in upper if x==a))
assert s.count('1234')==266 and s.count('12346')==7
