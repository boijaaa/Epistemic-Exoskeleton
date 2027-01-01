"""Exact replay and comparison. The decision policy is computed before accessing answers."""
import numpy as np
import sys
from pathlib import Path
from collections import Counter
from structure import save,certificate
H=343
S=823543
N=500000
W=1088

def compact():
    x=np.memmap('wall.bin',dtype='<u8',mode='r').reshape(-1,17)
    assert len(x)==S+N+H
    y=(x[:,-1]>>63).astype('B')
    d371=np.fromfile('width371.bin','<u2')
    assert np.array_equal(d371>>10,y[H:]) and not np.any(d371%1024)
    dat={'y':np.packbits(y),'w371':d371}
    for name,start,num in [('old',0,823200),('hold',S,N)]:
        v=np.fromfile(name+'.bin',dtype='<u2').reshape(num,5)
        alert=(v.max(axis=1)>>10)!=(v.min(axis=1)>>10)
        r=np.flatnonzero(alert | np.r_[False,alert[:-1]] | (v[:,1]%1024!=0) | (v[:,0]%1024!=0))
        dat[name+'_probe']=np.fromfile('probe.bin',dtype=np.uint8)[start:start+num]
        dat[name+'_votes']=v;dat[name+'_indices']=r
        dat[name+'_examples']=x[start+r]
    np.savez_compressed('audit.npz',**dat)

def simulate(row,width=1088,black=True,steps=345):
    # position nearest the wall is bit zero
    z=row&((1<<width)-1)
    if black:z|=(1<<W)-(1<<width)
    path=[z]
    for h in range(1,steps+1):
        z=(z<<11)|0b10000000101
        for _ in range(7):z=~(z|z>>1|z>>2)|((z>>1)&(z^(z>>2)))
        z&=(1<<(W-3*h))-1
        path.append(z)
    return path

def fmt(v,n=7):return format(v&((1<<n)-1),f'0{n}b')
def first_split(m,h,src,guess,g):
    assert h>=7
    for seq in (src,guess):
        assert all(fmt(b,10)in g[fmt(a,10)] for a,b in zip(seq,seq[1:]))
    assert all((a&1)==(b&1)for a,b in zip(src[:h],guess[:h]))
    assert src[h]&1!=guess[h]&1
    i=h-7; u,v=fmt(src[i]),fmt(guess[i])
    if {u,v}=={'0111111','1111111'}:label='A'
    else:
        assert {u,v}=={'0100010','0000010'}
        label='B'
    def fragment(a,l,r):return ''.join(str(j&1)for j in a[l:r])
    assert fragment(src,h-6,h)==fragment(guess,h-6,h)=='010010'
    assert {fragment(src,h,h+3),fragment(guess,h,h+3)}=={'010','100'}
    assert {fmt(src[h-4],5),fmt(guess[h-4],5)}=={'00010','01010'}
    return [label,u,v,fragment(src,h,h+3),fragment(guess,h,h+3)]

def inspect(data,name,start,y,g):
    v=data[name+'_votes']; rows=data[name+'_examples']; ix=data[name+'_indices']
    p=v>>10; b=p[:,1]; ones=p.sum(axis=1)
    flag=(ones>0)&(ones<5)
    maj=ones>=3
    extra={d:b.copy()for d in [7,14,28,49]}
    decoded={int(i):int(f'{int.from_bytes(row.tobytes(),"little"):01088b}'[::-1],2) for i,row in zip(ix,rows)}
    for i in np.flatnonzero(flag):
        for d,out in extra.items():out[i]=simulate(decoded[i],H+d)[H]&1
    truth=y[start+H:start+len(v)+H]
    bad=b!=truth
    tr=v[:,1]%1024
    assert (tr[bad]>0).all()
    rec=[]; audit=[]; cnt=Counter()
    assert set(ix.tolist())==set(np.flatnonzero(flag|np.r_[False,flag[:-1]]|(tr!=0)|(v[:,0]%1024!=0)).tolist())
    for i in ix:
        m=int(start+i);x=decoded[i];true=simulate(x)
        assert [z&1 for z in true[:H+1]]==y[m:m+H+1].tolist()
        for fill in [0,1]:
            guess=simulate(x,H,bool(fill))
            h=next((k for k,(u,z) in enumerate(zip(true[:H+1],guess[:H+1])) if (u^z)&1),0)
            assert h==v[i,fill]%1024 and (guess[H]&1)==p[i,fill]
            if fill==1 and h:
                branch=first_split(m,h,true,guess,g)
                cnt[(branch[0],bool(bad[i]))]+=1
                rec.append([m,7*m+3,h,7*h,m+h,7*(m+h)+3,int(bad[i]),*branch,int(flag[i]),truth[i],b[i],int(maj[i])])
        if flag[i] or bad[i]:
            audit.append([m,*p[i],int(flag[i]),int(maj[i]),*(s[i]for s in extra.values()),truth[i]])
    save(name+'_split','m t first_h first_delay first_absolute_m first_absolute_t endpoint_error type actual_W7 pred_W7 actual_triple pred_triple alert actual pred majority',rec)
    save(name+'_alerts','m white black neighbor1 neighbor2 neighbor3 alert majority extra7 extra14 extra28 extra49 actual',audit)
    endpoints=[r for r in rec if r[6]]
    times=Counter(r[4]for r in endpoints)
    eventkind={r[4]:r[7]for r in endpoints}
    assert all(eventkind[r[4]]==r[7] for r in endpoints)
    save(name+'_events','first_absolute_m first_absolute_t type n starts',[[t,7*t+3,eventkind[t],times[t],' '.join(str(r[0]) for r in endpoints if r[4]==t)]for t in sorted(times)])
    print(name,len(v),'A/B',cnt,'groups',len(times),Counter(eventkind.values()),'any',len(rec),len(set(r[4]for r in rec)))
    print('first h:',Counter(r[2]for r in endpoints))
    print('alerts',flag.sum(),'caught',bad[flag].sum(),'miss',bad[~flag].sum())
    print('2 way disagreement',sum(p[:,0]!=b),'both wrong',np.sum(bad & (p[:,0]==b)))
    measures=[]
    for mode,pred in [('black',b),('white',p[:,0]),('majority',maj),*[(f'extra{d}',a)for d,a in extra.items()]]:
        e=pred!=truth
        measures.append([name,mode,len(v),e.sum(),(bad&~e).sum(),(~bad&e).sum()])
        print(measures[-1])
    if name=='old':
        assert len(endpoints)==54 and len(times)==27
        assert Counter(r[7]for r in endpoints)=={'A':37,'B':17}
    return measures
def main():
    g=certificate()
    if '--compact' in sys.argv:compact()
    with np.load('audit.npz') as data:
        y=np.unpackbits(data['y'])[:S+N+H]
        results=inspect(data,'old',0,y,g)+inspect(data,'hold',S,y,g)
        save('results','sample method n wrong fixed new_errors',results)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
