import gzip
import os
os.environ['OPENBLAS_NUM_THREADS']=os.environ['OMP_NUM_THREADS']='1'
import numpy as np,csv
from circuits import R
from multiprocessing import Pool
X=np.array(R)[:,:32]*2.-1
groups=np.unique(X,axis=0,return_inverse=True)[1].reshape(-1)
fold=np.random.default_rng(531).permutation(264)[groups]%4
def run(key):
 f,s,limited=key
 train=X[fold!=f]; ids=np.where(fold==f)[0]
 n=12 if limited else 64
 rng=np.random.default_rng(s+100*f)
 init=[rng.normal(size=(a,b))/np.sqrt(a) for a,b in [(64+n,n),(n+32,32),(n+32,32)]]
 out=[]
 for guided in [0,1]:
  rng=np.random.default_rng(s+100*f+5000)
  W,V,P=[a.copy() for a in init]
  m=[0]*3; v=[0]*3
  for it in range(602):
   test=it in (0,601)
   y=X[ids] if test else train[rng.integers(len(train),size=96)]
   b=len(y); idx=np.arange(b)
   h=np.zeros((b,n)); hist=np.zeros_like(y); used=np.zeros_like(y)
   if test: pool=np.ones((b,len(train))); align=np.zeros(b); trace=[]
   cache=[]
   for t in range(16):
    z=np.hstack((h,hist))
    pred=np.tanh(z@V)
    logits=-5*abs(pred) if guided else z@P
    logits-=used*1e5
    prob=np.exp(logits-logits.max(1,keepdims=True));prob/=prob.sum(1,keepdims=True)
    q=logits.argmax(1) if test else (prob.cumsum(1)<rng.random((b,1))).sum(1).clip(max=31)
    if test:
     trace.append(q)
     # independent diagnostic based on consistent training examples
     cnt=pool.sum(1); bal=1-abs(pool@train)/cnt.clip(min=1)[:,None]
     align+=bal[idx,q]-(bal*(1-used)).sum(1)/(32-t)
     pool*=train[:,q].T==y[idx,q,None]
    used[idx,q]=1
    if not limited:hist[idx,q]=y[idx,q]
    inp=np.zeros((b,64));inp[idx,q+32*(y[idx,q]>0)]=1
    u=np.hstack((inp,h))
    h=.65*h+.35*np.tanh(u@W)
    prob[idx,q]-=1
    cache.append((z,pred,prob,u,h))
   z=np.hstack((h,hist)); pred=np.tanh(z@V)
   score=((pred>=0)==(y>0))*(1-used)
   reward=(pred*y*(1-used)).sum(1)/16
   if test:
    assert np.all(used.sum(1)==16)
    for j,k in enumerate(ids):out.append([f,s,'ABCD'[limited+2*guided],min(it,600),k,int(score[j].sum()),align[j]/16,' '.join(map(str,np.array(trace)[:,j]))])
    if it:
     # Replay another case's sequence on each target, preserving query frequencies.
     orders=np.array(trace).T
     replays=[]
     for offset in range(1,21):
      hh=np.zeros_like(h); raw=np.zeros_like(hist); mask=np.ones_like(used)
      for qq in np.roll(orders,offset,axis=0).T:
       inp=np.zeros((b,64));inp[idx,qq+32*(y[idx,qq]>0)]=1
       hh=.65*hh+.35*np.tanh(np.hstack((inp,hh))@W)
       if not limited:raw[idx,qq]=y[idx,qq]
       mask[idx,qq]=0
      replays.append(((((np.hstack((hh,raw))@V)>=0)==(y>0))*mask).sum(1))
     for j,val in enumerate(np.mean(replays,0)):out[-b+j].append(val)
     break
   # training, including first batch on next iteration only
   if test:continue
   dW=dV=dP=dh=0
   adv=(reward-reward.mean())[:,None]
   for t in reversed(range(17)):
    if t<16:
     z,pred,prob,u,h=cache[t]
     du=.35*dh*(1-np.tanh(u@W)**2)
     dW+=u.T@du;dh=.65*dh+du@W[64:].T
     if not guided:dP+=z.T@(prob*adv)
    dv=pred-y
    dV+=z.T@dv;dh+=dv@V[:n].T
   for i,(p,g) in enumerate(zip((W,V,P),(dW,dV,dP))):
    g=g/b;m[i]=.9*m[i]+.1*g;v[i]=.999*v[i]+.001*g*g
    p-=.008*m[i]/(1-.9**it)/(np.sqrt(v[i]/(1-.999**it))+1e-8)
 return out
if __name__=='__main__':
 with Pool(6) as p,gzip.open('results.csv.gz','wt') as file:
  w=csv.writer(file);w.writerow('fold seed arm step id correct16 balance_gain queries replay16'.split())
  for rows in p.imap(run,[(f,s,l) for s in range(5) for f in range(4) for l in range(2)]):
   w.writerows(r if len(r)==9 else r+[''] for r in rows);file.flush()
