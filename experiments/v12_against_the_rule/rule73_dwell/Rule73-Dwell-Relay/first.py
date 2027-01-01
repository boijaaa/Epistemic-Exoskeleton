"""Prioritize an input collision before observing the output. T tuples encoded as 3-digit integers."""
from collections import defaultdict
from csv import writer,DictReader
from pathlib import Path
import numpy as np

def parse(y):
    M=np.flatnonzero((y[:-2]==1)&(y[1:-1]==0)&(y[2:]==1))
    R=(np.diff(M)-2)//3
    assert np.array_equal(3*R+2,np.diff(M)) and 1<=min(R)<=max(R)<=7
    z=y[:len(y)//3*3].reshape(-1,3)@np.array([4,2,1],dtype='B')
    ix=np.flatnonzero(z==5)
    assert (ix*3==M[::3]).all()
    ts=np.stack([np.add.reduceat((z==v).astype('i'),ix)[:-1]for v in (1,2,4)],axis=1)
    assert np.array_equal(ts,R[:len(R)//3*3].reshape(-1,3)+[0,1,0])
    return M[::3],(ts@[100,10,1]).tolist()
def base(T):
    rows=list(DictReader(open('forks.csv')))
    assert len(rows)==4
    for n,row in enumerate(rows):
        a,b=int(row['round1']),int(row['round2'])
        assert T[a:a+10]==T[b:b+10]==list(map(int,row['common_history'].split()))
        assert [T[a+10],T[b+10]]==[int(row['next1']),int(row['next2'])]
        yield n+1,a,b
def select(T,k,cut):
    first={}
    for j in range(cut,len(T)-k+1):
        i=first.setdefault(tuple(T[j:j+k]),j)
        if j-i>=k+1:return i,j
def stage(T,k,cut):
    pair=select(T,k,cut)
    if pair is None:return None
    i,j=pair;h=k
    while j+h<len(T) and T[i+h]==T[j+h]:h+=1
    if j+h>=len(T):return 'pending'
    a=i+h-k;b=j+h-k
    assert a>=cut and a+k<b and T[a:a+k]==T[b:b+k] and T[a+k]!=T[b+k]
    return [k,cut,i,j,h,a,b,T[a+k],T[b+k],b+k+1]
def main(T):
    print('Complete rounds',len(T))
    out=open('generations.csv','w',newline='');L=writer(out)
    L.writerow('start depth cut first second total_match aligned_first aligned_second next1 next2 exclusive_end'.split())
    for name,k,cut in [('empty',1,0),('ten',10,0)]+[('V'+str(n),11,b+11)for n,a,b in base(T)]+[('fresh',10,198071)]:
        while True:
            x=stage(T,k,cut)
            print(name,k,cut,x)
            if x is None or x=='pending':break
            L.writerow([name,*x]);cut=x[-1];k+=1
    out.close()
    for n,a,b in base(T):
        print('V',n,'prior',T[a-1],T[b-1])
        for k in range(10,-1,-1):
            s=T[b+10-k:b+10]
            seen={}
            for i in range(b+11,len(T)-k):
                if T[i:i+k]!=s:continue
                v=T[i+k]
                prior=[j for w,j in seen.items()if j+k<i and w!=v]
                if prior:
                    j=min(prior)
                    print('V',n,'after',b+11,'recovered',k,j,i,T[j+k],v)
                    break
                seen.setdefault(v,i)
            else:continue
            break
if __name__=='__main__':
    import sys
    y=np.fromfile(sys.argv[1],dtype='B')&1
    S,T=parse(y)
    main(T)
