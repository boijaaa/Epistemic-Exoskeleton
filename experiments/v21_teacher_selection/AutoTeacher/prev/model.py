"""AK v0.8 recurrent observer, vectorized over a shared set of example rows.
The tanh prediction is twice the predicted Bernoulli probability minus one.
Only the student sees the peer distribution. Both get the same truth stream.
"""
import numpy as np

class Observer:
    def __init__(self,n,history,seed):
        self.n,self.history=n,history
        self.t=0
        rng=np.random.default_rng(seed)
        self.w=rng.standard_normal((64+n,n))/np.sqrt(64+n)
        self.v=rng.standard_normal((n+(32 if history else 0),32))/np.sqrt(n+32)
        self.m=[np.zeros_like(p) for p in (self.w,self.v)]
        self.s=[np.zeros_like(p) for p in (self.w,self.v)]

    def observe(self,q,visible):
        # Each problem starts with empty state, no example bank or earlier solutions.
        steps,batch=len(q),len(visible)
        assert visible.shape==(batch,steps)
        z=np.zeros((steps+1,batch,len(self.v)))
        f=np.empty((steps,batch,self.n))
        keys=q[:,None]+32*(visible.T>0)
        emb=self.w[keys]
        for j,col in enumerate(q):
            h=z[j,:,:self.n]
            f[j]=np.tanh(emb[j]+h@self.w[64:])
            z[j+1,:,:self.n]=.65*h+.35*f[j]
            if self.history:
                z[j+1,:,self.n:]=z[j,:,self.n:]
                z[j+1,:,self.n+col]=visible[:,j]
        # Each entry depends exclusively on observations at or before that prefix.
        pred=np.tanh(z@self.v)
        return pred,(z,f,keys)

    def predict(self,q,visible):
        return self.observe(q,visible)[0][-1]

    def update(self,cache,dy):
        z,f,keys=cache
        dw=np.zeros_like(self.w)
        dv=z.reshape(-1,len(self.v)).T@dy.reshape(-1,32)
        dh=dy@self.v[:self.n].T
        for j in reversed(range(len(f))):
            du=.35*dh[j+1]*(1-f[j]*f[j])
            dw[64:]+=z[j,:,:self.n].T@du
            if keys[j].min()%32==keys[j].max()%32 and np.all(keys[j]%32==keys[j,0]%32):
                # Exactly two possible input embeddings at each step.
                a=keys[j]%32
                col=a[0]
                choose=keys[j]==col
                dw[col]+=du[choose].sum(axis=0)
                dw[col+32]+=du[~choose].sum(axis=0)
            else:
                # Individualized probes in the exploratory experiment.
                np.add.at(dw,keys[j],du)
            dh[j]+=.65*dh[j+1]+du@self.w[64:].T
        self.t+=1
        for i,(p,g) in enumerate(((self.w,dw),(self.v,dv))):
            g/=z.shape[1]
            self.m[i]=.9*self.m[i]+.1*g
            self.s[i]=.999*self.s[i]+.001*g*g
            p-=.008*(self.m[i]/(1-.9**self.t))/(np.sqrt(self.s[i]/(1-.999**self.t))+1e-8)

def step(pair,q,y,role,weight):
    """The same minibatch, observations, truth values and update count for both.
    y contains training rows only. A teacher does not see the target before advising.
    """
    visible=y[:,q]
    (h,ch),(a,ca)=[net.observe(q,visible) for net in pair]
    # Observed answers are inputs. Supervise only predictions for yet unseen entries.
    mask=np.ones((len(q)+1,1,32))
    for j,k in enumerate(q): mask[j+1:,0,k]=0
    th=(1-weight)*y+weight*a if role=='A' else y
    ta=(1-weight)*y+weight*h if role=='H' else y
    # Derivative of cross-entropy for p=(1+tanh(logit))/2.
    pair[0].update(ch,(h-th)*mask)
    pair[1].update(ca,(a-ta)*mask)
