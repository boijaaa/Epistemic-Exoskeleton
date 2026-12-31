"""Learner. Only anonymous IDs, state, chosen ranks, a returned bit and binary reward."""
import numpy as np
S=5
Q=480
NONE=480
A=5
SIZES=(1200000,240000,144000,96000)
def first(s,q,b,r,y):
    assert s.min()>=0 and s.max()<S and q.max()<=NONE
    # A random rank was chosen independently of the question.
    def agg(code,size,shape):
        return (np.bincount(code,minlength=size).reshape(shape),
                np.bincount(code,weights=y,minlength=size).reshape(shape))
    n0,h0=agg(s*A+r,S*A,(S,A))
    rate=h0/np.maximum(1,n0)
    solo=rate.argmax(axis=1)
    ix=(((s*(Q+1)+q)*2+b)*A+r)
    n,h=agg(ix,S*(Q+1)*2*A,(S,Q+1,2,A))
    v=(h+20*rate[:,None,None,:])/(n+20)
    ranks=v.argmax(axis=-1)
    ranks[:,NONE,:]=solo[:,None]
    p=n.sum(axis=-1)
    estimates=(p*v.max(axis=-1)).sum(axis=2)/np.maximum(1,p.sum(axis=2))
    best=np.argsort(-estimates[:,:Q],axis=1,kind='stable')[:,:24]
    return ranks,best,rate,n,h
def race(s,q,y,menu,keep):
    ix=s*(Q+1)+q
    count=np.bincount(ix,minlength=S*(Q+1)).reshape(S,-1)
    hits=np.bincount(ix,weights=y,minlength=S*(Q+1)).reshape(S,-1)
    which=np.column_stack((np.full(S,NONE),menu))
    n=np.take_along_axis(count,which,axis=1)
    h=np.take_along_axis(hits,which,axis=1)
    assert n.min()>0
    speed=h/n
    if keep:
        order=np.argsort(-speed[:,1:],axis=1,kind='stable')[:,:keep]
        winner=np.take_along_axis(menu,order,axis=1)
    else:
        winner=which[np.arange(S),speed.argmax(axis=1)]
    return winner,which,n,h
