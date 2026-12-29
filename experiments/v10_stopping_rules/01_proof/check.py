"""Independent checks, with no imports from the search implementation."""
import json
from pathlib import Path
from collections import Counter
from math import factorial
import csv

root=Path(__file__).resolve().parent
def check(b):
    if not b: raise ValueError('verification failed')
r=json.loads((root/'results/record.json').read_text())
z=[1 if a=='+' else -1 for a in ''.join((root/'polynomial.txt').read_text().split())]
check(len(z)==256)
# Construct coefficients by subset sums, independent of the block product code.
pairs=r['proof']['factors']
check(pairs==[[2**i,-1] for i in range(8)])
terms=Counter()
for m in range(1<<len(pairs)):
    k=0;v=1
    for i,(p,s) in enumerate(pairs):
        if (m>>i)&1: k+=p;v*=s
    terms[k]+=v
check(dict(terms)==dict(enumerate(z)))
# Direct evaluation of the two reported expressions and uniqueness argument.
groups=[[],[]]
rows=[]
for n,c in enumerate(z):
    j,i=divmod(n,16)
    a,b=z[i]<0,z[16*j]<0
    features=(int(a),int(b))+tuple(int(t) for t in format(i%8,'03b')[::-1]+format(j%8,'03b')[::-1])
    rows.append(features)
    check(((a or b) and not (a and b))==(c<0))
    check(((a or b)!=(c<0))==(a and b))
    groups[c<0].append(n)
check(len(set(rows))==256 and rows[119]==(1,)*8)
check([rows[8],rows[128]]==[(1,0)+(0,)*6,(0,1)+(0,)*6])
check(len(groups[0])==len(groups[1])==128)
with (root/'results/groups.csv').open() as f:
    tab=list(csv.DictReader(f))
    for i,k in enumerate(['plus','minus']):check([int(t[k]) for t in tab]==groups[i])
for k in range(9):
    a,b=[sum(pow(n,k) for n in g) for g in groups]
    check([k,a,b,a-b]==r['proof']['moments'][k])
    check(a-b==(0 if k<8 else factorial(8)*2**28))
# Independently test the multiplicities using repeated synthetic division.
hist=Counter()
for i in range(32768):
    c=[1]+[(-1)**int(t) for t in format(i,'015b')]
    depth=0
    while sum(c)==0:
        div=[c[-1]]
        for v in c[-2:0:-1]:div.append(div[-1]+v)
        check(-div[-1]==c[0])
        c=div[::-1]
        depth+=1
    hist[depth]+=1
check(hist=={int(k):v for k,v in r['enumeration']['counts'].items()})
t=r['tests']
check(t['balance']['expression']=='(x0|x1)' and t['balance']['errors']==64)
check(t['audit_balance']['expression']=='((x0|x1)&g((x0&x1)))' and t['audit_balance']['table']=='10')
check([h['extra'] for h in r['delays']]==list(range(5,12)))
check([h['n'] for h in t['audit_balance']['history']]==[119,23,17,18,33])
check([h['left'] for h in t['audit_balance']['history']]==[0,8,4,2,1])
check(all(z[h['n']]==1 for h in t['audit_balance']['history']))
check(not r['mutated_255']['verified'])
print('OK: independent subset expansion, expressions, groups, powers, multiplicities, trace checks')
