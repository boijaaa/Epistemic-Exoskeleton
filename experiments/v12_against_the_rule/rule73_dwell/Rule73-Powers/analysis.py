"""Analyze rows in wall.bin; no float ordering or hash collisions."""
import csv
import numpy as np
def save(file,head,rows):
    with open(file+'.csv','w',newline='') as f:csv.writer(f).writerows([head.split()]+rows)
X=np.fromfile('wall.bin','<u8').reshape(823543,17)
Y=X[:,-1]>>63
def word(m,d):
    return f'{int.from_bytes(X[m].tobytes(),"little"):01088b}'[:d][::-1]
def report():
    order=np.lexsort(X.T)
    results=[];collisions=[]
    for d in (7,49,343):
        i=order[order<len(Y)-d]
        a,b=i[:-1],i[1:]
        common=np.zeros(len(a),dtype=int)
        for j in range(16,-1,-1):
            k=np.flatnonzero(common==(16-j)*64)
            if not len(k):break
            v=X[a[k],j]^X[b[k],j]
            bits=np.searchsorted(np.left_shift(np.uint64(1),np.arange(64,dtype=np.uint64)),v,side='right')
            common[k]+=64-bits
        g=np.r_[0,np.flatnonzero(common<d)+1]; sizes=np.diff(np.r_[g,len(i)])
        truth=Y[i+d]
        ones=np.add.reduceat(truth,g).astype(np.int64)
        mixed=(ones!=0)&(ones<sizes)
        minimum=int(np.minimum(ones,sizes-ones).sum())
        pairs=int((ones*(sizes-ones)).sum())
        results.append([d,len(i),len(g),(sizes>1).sum(),mixed.sum(),pairs,minimum,common.max()])
        if d==49:
            for k in np.flatnonzero(mixed):
                group=i[g[k]:g[k]+sizes[k]]
                l=min(group[Y[group+d]==0]);r=min(group[Y[group+d]==1])
                collisions.append([word(l,d),l,r,sizes[k]-ones[k],ones[k]])
        # Sorted adjacent pairs suffice: every prefix of equal bits forms one interval.
        curves=[]
        for h in range(1,d+1):
            unequal=Y[a+h]!=Y[b+h]
            j=np.argmax(np.where(unequal,common,-1))
            curves.append([h,7*h,int(common[j])+1,int(a[j]),int(b[j])])
        save('curve'+str(d),'h delay min_width_in_prefix m_a m_b',curves)
        print('d',d,results[-1],'last',curves[-1],'first fail',next((r for r in curves if r[2]>d),None))
        if d==49:
            assert curves[-1][2]==61
            assert all(r[2]<=49 for r in curves[:35]) and curves[35][2]>49
        if d==343:assert common.max()==89
    save('groups','d starts distinct repeated_groups mixed_groups opposite_pairs min_errors maximum_shared_width',results)
    save('conflicts49','word m_white m_black n_white n_black',collisions)
    assert word(2792,49)==word(3028,49)
    assert list(Y[2792:2841])==list(Y[3028:3077]) and (Y[2841],Y[3077])==(0,1)
    assert word(243966,60)==word(343312,60) and Y[243966+49]!=Y[343312+49]
    assert word(407823,89)==word(627506,89) and Y[407823+343]!=Y[627506+343]
    for d in (49,343):
        i=np.arange(0,len(Y)-d,d)
        if d==49:
            z=X[i,-1]>>15
            keys,cnt=np.unique(z,return_counts=True)
            mixed=np.intersect1d(z[Y[i+d]==0],z[Y[i+d]==1])
            print('aligned 49',len(i),len(mixed))
            assert word(557963,49)==word(669879,49) and Y[557963+49]!=Y[669879+49]
def verify_case(m,d,fill):
    # Python integer version, string ordering of spatial bits.
    v=int(word(m,d),2)
    if fill:v|=((1<<(2*d+1))-1)<<d
    first=0
    for h in range(1,d+1):
        v=v<<11|0b10000000101
        for r in range(7):
            v=~(v|v>>1|v>>2)|((v>>1)&(v^(v>>2)))
        v&=(1<<(3*(d-h)+1))-1
        if first==0 and (v&1)!=int(Y[m+h]):first=h
    return first+1024*v
def predictions():
    q=np.fromfile('forecasts.bin','<u2').reshape(823543-49,4)
    rows=[]
    for k,d in enumerate([343,343,49,49]):
        pred=q[:len(Y)-d,k]
        hit=pred>>10==Y[d:]
        first=pred%1024
        errors=np.flatnonzero(~hit)
        allmiss=np.flatnonzero(first)
        rows.append([d,k%2,len(hit),len(errors),len(allmiss),first[allmiss].min(),errors[0]])
        print('fill',rows[-1])
        if d==343:
            save('errors343_'+str(k),'m t first_error_h actual predicted',[[i,7*i+3,first[i],Y[i+d],pred[i]>>10] for i in allmiss])
        cases=np.unique(np.r_[0:5,errors[:40],allmiss[-20:],np.arange(100,len(hit),30031)])
        for m in cases:assert verify_case(m,d,k%2)==pred[m]
    save('forecast_summary','d fill count endpoint_errors any_errors first_h first_endpoint_error_m',rows)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    report()
    predictions()
