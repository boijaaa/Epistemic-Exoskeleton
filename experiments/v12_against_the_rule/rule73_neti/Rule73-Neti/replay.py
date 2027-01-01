"""Check every long grammatical prefix and all large widths in center.bin."""
import csv,struct
from collections import Counter
import numpy as np
from peel import H,alphabet,prefix,decode
from line import C,X
raw=np.memmap('center.bin',mode='r',dtype='<u8').reshape(-1,2)
z=raw[:,0];h=raw[:,1]
assert len(z)==6000000 and np.all(z&1) and not np.any(z&h)
for lo in range(0,len(z)-1,200000):
 hi=min(lo+200000,len(z)-1)
 a=z[lo:hi];b=h[lo:hi]
 for _ in range(2):
    right=a>>1;left=(a<<1)|(right&1)
    a,b=~(a|b),a&(right^left)
 mask=(1<<62)-1
 assert np.all((a^z[lo+1:hi+1])&mask==0) and np.all((b^h[lo+1:hi+1])&mask==0)
print('Two-step clock checks',len(z)-1)
for row in csv.DictReader(open('strips.csv')):
 t=int(row['time'])
 assert X(t)[:55]==row['half_row']
print('Independent matching strips checked')
assert 1+int(np.count_nonzero((z[:-1]&3)==1))==3603951
# Check iff L>=2 using every odd time t >= 11, including times without a collision.
lookup=np.zeros((27,27),dtype=bool)
for b in H:
 if b[0]=='1':
    for c in H[b]:lookup[int(b,3),int(c,3)]=True
counters=Counter();branch=Counter();best=0;examples={};high=[]
for lo in range(5,len(z),200000):
 hi=min(lo+200000,len(z))
 a=z[lo-5:hi-5];b=h[lo-5:hi-5]
 new0=~(a|b); new2=a&(((a<<1)|((a>>1)&1))^(a>>1))
 def letter(i):return 1-((new0>>i)&1)+((new2>>i)&1)
 def block(i):return 9*letter(i)+3*letter(i+1)+letter(i+2)
 good=lookup[block(0),block(3)]
 collision=(z[lo-1:hi-1]&3)==1
 large=collision&((z[lo:hi]&31)==31)
 assert not np.any(large&~good)
 assert not np.any(good&~collision)
 for index in np.flatnonzero(good)+lo:
    t=2*int(index)+1
    k=(int(z[index])^(int(z[index])+1)).bit_length()-1
    w=C(t-9)
    words=[w[i:i+3]for i in range(0,60,3)]
    L,m,u,v=decode(words)
    assert k==m and -3<=k-3*L<=1
    if L>=4:assert decode(words[2:])[1]==k-6
    counters[k-3*L]+=1
    examples.setdefault(k-3*L,(t,k,L))
    branch['cycle'if words[0]in ('100','111')else'other']+=1
    r=(k+1)//3
    assert r in (L-1,L)
    if k>=5:
        best=max(best,k)
        if k>=17:
            assert X(t-3)[:6*r]=='100000'*r
            assert X(t-9)[:6*r:6]==('10'*r)[:r]
            high.append([t,k,4*k-1,L,r,' '.join(words[:L]),words[L],u,v]+[X(t-d)[:36]for d in (1,3,6,9,12)])
print('L>=2 count',sum(counters.values()),'delta',sorted(counters.items()),'examples',examples)
print('branch',branch)
print('large k>=5',int(np.count_nonzero(((z[:-1]&3)==1)&((z[1:]&31)==31))))
assert best==19 and len(high)==18
print('k>=17',len(high),'distinct 36-cell rows at t minus 1,3,6,9,12', [len({v[i] for v in high}) for i in range(9,14)])
with open('high.csv','w',newline='')as f:
 out=csv.writer(f);out.writerow(['time','pairs','width','L','r','path','next','u','v']+['minus'+str(i)for i in (1,3,6,9,12)]);out.writerows(high)
