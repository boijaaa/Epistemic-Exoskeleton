"""Independent bytewise enumeration of long exact matches and their split positions."""
import numpy as np
import csv
from first import parse,base
from gates import channel
def pairs(T,k):
    # Include the terminal window even when the next round is unknown.
    X=np.asarray(T,dtype='<u2')
    z=np.ascontiguousarray(np.lib.stride_tricks.sliding_window_view(X,k)).view('V'+str(k*2)).ravel()
    order=z.argsort(kind='stable');s=z[order]
    hits=np.flatnonzero(s[1:]==s[:-1])
    out=[]
    for h in hits:
        i=h+1
        while i<len(z) and s[h]==s[i]:
            out.append((int(order[h]),int(order[i])));i+=1
    return sorted(out)
def summary(w):
    y=w&1; S,T=parse(y)
    print('samples',len(y),'steps',7*len(y)-4,'complete',len(T),'last marker',S[-1])
    rows=[];k=10;previous=pairs(T,k)
    assert previous
    while previous:
        for i,j in previous:
            if j+k>=len(T) or T[i+k]==T[j+k]:continue
            c,u=channel(T[i+k],T[j+k])
            z=list(map(int,str(T[i+k])))
            z[1]-=1
            delay=sum(2+3*a for a in z[:c])+3*(u-1)
            a,b=S[i+k]+delay,S[j+k]+delay
            assert y[S[i]:a+7].tobytes()==y[S[j]:b+7].tobytes() and y[a+7]!=y[b+7]
            assert w[a+2]>>3&1!=w[b+2]>>3&1
            assert (w[a+2]>>3&1)==1-y[a+7] and (w[b+2]>>3&1)==1-y[b+7]
            row=[k,i,j,S[i],S[j],T[i+k],T[j+k],(1,2,4)[c],u,a+2,b+2,(w[a+2]>>3)&1,(w[b+2]>>3)&1,a+7,b+7]
            print(*row)
            rows.append(row)
        k+=1;previous=pairs(T,k)
    print('unique length',k,'windows',len(T)-k+1)
    print('verified 10-forks from previous report')
    for n,i,j in base(T):
        where=[a for a in range(len(T)-9)if T[a:a+10]==T[i:i+10]]
        print('V',n,'positions',where)
    with open('splits.csv','w',newline='')as f:
        o=csv.writer(f)
        o.writerow('depth round1 round2 start1 start2 next1 next2 symbol threshold read1 read2 cell1 cell2 split1 split2'.split())
        o.writerows(rows)
    if __import__('pathlib').Path('matches.csv').exists():
        g=sorted((int(r['depth']),int(r['a']),int(r['b'])) for r in csv.DictReader(open('matches.csv')))
        assert g==sorted(tuple(a[:3])for a in rows)
    if len(T)>198080:
        assert pairs(T[:198070],11)==[] and len(pairs(T[:198070],10))==4
        p=pairs(T[198071:],10)
        print('fresh >=10 first roots',[(i+198071,j+198071)for i,j in p][:24])
if __name__=='__main__':
    import sys
    summary(np.fromfile(sys.argv[1],'B'))
