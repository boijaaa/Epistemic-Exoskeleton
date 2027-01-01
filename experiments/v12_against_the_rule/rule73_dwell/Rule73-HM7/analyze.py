"""Run after orbit.cpp (orbit.bin), or use the shipped compact observations."""
import csv,sys
from pathlib import Path
import numpy as np
from proof import check,U
if not __debug__: raise RuntimeError('Use Python without -O')
N=7**8
def save(file,head,rows):
    with open(file+'.csv','w',newline='') as f:
        csv.writer(f).writerows([head.split()]+rows)
def extract(path):
    X=np.memmap(path,mode='r',dtype=np.uint64,shape=(N,3))
    assert Path(path).stat().st_size==N*24
    C=((X[:,0]>>2)&1).astype('B')
    M=N//7
    # m=0..M-2 give seven complete phases; only phase 0 is used for m=M-1.
    E=np.zeros((M,7),dtype='B')
    for r,u in enumerate(U):
        t=3+r
        # rightmost of 7 inside sites has bit 6; first site is 4m-4+u-7
        shift=12+u-7-4*(t//7)
        v=(X[t::7,2]>>shift)&127
        E[:len(v),r]=v
        for m in range(4):
            E[m,r]=sum(((int(X[7*m+t,0])>>abs(4*m-4+u-d))&1)<<(7-d) for d in range(1,8))
    np.savez_compressed('observations.npz',C=np.packbits(C),E=E)
    return C,E
def summary(v,h):
    neq=(v[h:]!=v[:-h])
    ends=np.r_[-1,np.flatnonzero(neq),len(neq)]
    lens=np.diff(ends)-1
    i=lens.argmax()
    cnt=np.empty(len(neq)+1,dtype=np.int32)
    cnt[0]=0
    np.cumsum(neq,dtype=np.int32,out=cnt[1:])
    errs=cnt[h:]-cnt[:-h]
    starts=np.flatnonzero(errs==0)
    return [len(errs),int(lens[i]),int(ends[i]+1),int(errs.min()),len(starts),
            int((lens>=h).sum()),int((starts%h==0).sum())]
def kernel(v,top,name):
    union=set()
    for j in range(top+1):
        d=7**j
        a=v[:49*d].reshape(49,d)[1:].T
        pats=set(map(bytes,np.packbits(a,axis=1)))
        union.update(pats)
        assert len(pats)==d and len(union)==sum(7**k for k in range(j+1))
        yield [name,j,d,len(pats),len(union)]
def run():
    check('.')
    if len(sys.argv)==2:
        C,E=extract(sys.argv[1])
    else:
        with np.load('observations.npz') as o:
            E=o['E']; C=np.unpackbits(o['C'])[:N]
    assert len(C)==N and E.shape==(7**7,7)
    y=E[:,0]>>6
    assert np.array_equal(E[:-1]>>6,np.stack([y[:-1],y[:-1],1-y[:-1],1-y[1:],y[1:],y[1:],1-y[1:]],axis=1))
    assert not any(w in y.tobytes() for w in (bytes([1,1]),bytes([0,0,0]),bytes([1,0,1,0,1])))
    save('kernel','series depth stride distinct cumulative',list(kernel(C,6,'C'))+list(kernel(y,5,'y')))
    data=[]
    for k in range(1,8):
        p=7**k
        for key,v,h in [('C',C,p),('y',y,p//7)]:
            data.append([key,p,h]+summary(v,h))
    header='series physical_lag samples starts_tested longest first_longest min_mismatch matching_starts runs aligned'
    save('scales',header,data)
    widths=[]
    for d in range(1,8):
        widths.append(['phase_0',343,49,d]+summary(E[:,0]>>(7-d),49))
        z=np.zeros(len(y)-1,dtype='uint64')
        for j in range(7):
            z=(z<<d)|(E[:-1,j]>>(7-d)).astype('uint64')
        widths.append(['all_phases',343,49,d]+summary(z,49))
    save('widths',header.replace('samples','samples depth'),widths)
    # Matched controls: same number of comparisons at nearby shifts. Descriptive only.
    controls=[]
    for key,v,top in [('C',C,7),('y',y,6)]:
        for k in range(1,top+1):
            d=7**k
            n=len(v)-d-2
            a=v[:n]
            for h in range(d-2,d+3):
                b=v[h:h+n]
                ma=a.mean();mb=b.mean()
                rho=((a&b).mean()-ma*mb)/(ma*(1-ma)*mb*(1-mb))**0.5
                controls.append([key,d,h,n,round(float((a==b).mean()),8),round(float(rho),8)])
    save('controls','series target_stride stride n agreement pearson',controls)
    # Example of 6-site agreement over 49 samples and the first extra bit.
    idx=179013
    v=E[:,0]
    blk=v[idx:idx+49]; nxt=v[idx+49:idx+98]
    assert np.array_equal(blk^nxt,np.r_[np.zeros(48),1])
    save('witness','j m time position_left word7 m2 time2 position2_left word7_second',
       [[j,i,7*i+3,4*i-11,f'{v[i]:07b}'[::-1],i+49,7*i+346,4*i+185,f'{v[i+49]:07b}'[::-1]] for j,i in enumerate(range(idx,idx+49))])
    print('All orbit checks passed.')
if __name__=='__main__':run()
