from ast import literal_eval
import csv
from packet import states,check,window
from collections import Counter
with open('reference.csv') as fi:
    ref={int(r['rule']):r['walk'] for r in csv.DictReader(fi)}
results={}
with open('results.txt') as fi:
    for s in fi:
        a,b=s.split(' ',1)
        results[int(a)]=literal_eval(b)
assert sorted(results)==list(range(256))
for R in results:
    # Independent scalar evolution for translation, signs and background.
    X=[0]*30+[1]+[0]*30
    it=states(R)
    for t in range(24):
        a,b=next(it)
        assert [window(a,b,j-30+t,1) for j in range(61)]==X
        X=[(R>>(4*x+2*y+z))&1 for x,y,z in zip([X[0]]+X,X,X[1:]+[X[-1]])]
    cert=results[R]
    if cert:
        L,T,P,dx=cert
        assert check(R,L,T,P)==dx
    assert bool(cert)==(ref[R]=='yes')
print('Certificate start times',Counter(c[1] for c in results.values() if c))
print('Without a certificate',Counter(ref[i] for i in results if not results[i]))
