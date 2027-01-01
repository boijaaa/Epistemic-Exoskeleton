"""Test suffix inheritance on disjoint pairs. m and interval endpoints start from 0."""
from pathlib import Path
import sys,csv
if not __debug__:raise SystemExit('Do not run with -O.')
def observed(name,i,j,n):
    assert y[i:i+n]==y[j:j+n] and (y[i+n],y[j+n])==(48,49)
    a,b=z[i+n-7],z[j+n-7]
    kind={(63,127):'A',(34,2):'B'}[a,b]
    print(name,kind,n,i,j,'prev',y[i-1:i],y[j-1:j],'next',y[i+n:i+n+3],y[j+n:j+n+3])
    return y[i:i+n]
def first(w,cut): # Return earliest completion at each given length, using disjoint words incl outcome.
    best=None
    for u,v in [(b'0',b'1'),(b'1',b'0')]:
        i=y.find(w+u,cut)
        if i<0: continue
        j=y.find(w+v,i+len(w)+1)
        if j<0: continue
        pair=(j+len(w)+1,i,j) if u==b'0' else (j+len(w)+1,j,i)
        if best is None or pair<best:best=pair
    return best
def longest(V,cut):
    lo=0; hi=len(V)+1
    while lo+1<hi:
        k=(lo+hi)//2
        if first(V[-k:],cut):lo=k
        else:hi=k
    return lo,first(V[-lo:],cut) if lo else None
def growing(V,cut,name,step=1):
    rows=[]
    for k in range(7,len(V)+1,step):
        q=first(V[-k:],cut)
        if not q:break
        end,i,j=q
        assert cut<=min(i,j) and max(i,j)-min(i,j)>k and end==max(i,j)+k+1
        rows.append([name,k,cut,i,j,end])
        cut=end
    return rows
z=Path('words.bin').read_bytes()
if len(sys.argv)>1:z=z[:int(sys.argv[1])]
y=z.translate(bytes(48+(i&1) for i in range(256)))
V=observed('source',534350,838631,254)
A=observed('second',1777626,3526214,269)
A3=observed('third',4286971,4598473,271)
B=observed('B',1468454,449896,285)
print('samples',len(y),'time',7*(len(y)-1)+3)
for a in b'01':
    for b in b'01':
        s=bytes([a])+V+bytes([b])
        i=y.find(s); hits=[]
        while i>=0:
            hits.append(i+1);i=y.find(s,i+1)
        print(chr(a)+'V'+chr(b),hits)
allrows=[]
for cut in [838886,1323886]:
    print('V-recovered',cut,longest(V,cut))
    rows=growing(V,cut,'V-'+str(cut))
    print(len(rows),'last',rows[-1]);allrows+=rows
print('same suffix V,A',next(k for k in range(254) if V[-1-k]!=A[-1-k]))
with open('relay.csv','w',newline='')as f:
    out=csv.writer(f);out.writerow('series length cut start0 start1 exclusive_end'.split());out.writerows(allrows)
