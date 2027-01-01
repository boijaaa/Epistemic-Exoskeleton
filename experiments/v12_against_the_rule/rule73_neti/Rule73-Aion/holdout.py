# Secondary test: only old states are visible to the query chooser.
import numpy as np, csv
def run(namefile,savefile):
 d=np.load(namefile)
 X=np.unpackbits(d['features'],axis=-1,bitorder='little').astype('i2')
 equal=np.all(d['future'][:,1:]==d['future'][:,0:1],axis=2)
 n=len(X);i=np.arange(n);rows=[]
 for name in ['near','frozen','active','pluspast','past','fallback','expected']:
    x=X[:,:,64:] if name=='past' else X if name=='pluspast' else X[:,:,:64]
    live=np.ones(x.shape[:2],bool)[:,1:]
    checked=np.zeros((n,x.shape[2]),bool)
    for t in range(1,9):
        if name=='near':p=np.full(n,t-1)
        else:
            use=live if name!='frozen' else np.ones_like(live)
            cnt=use.sum(1)[:,None]
            a=(use[:,None,:].astype('i2')@x[:,1:,:]).squeeze(1)
            # Tie by position. With one remaining example, test the next unread bit.
            gain=np.minimum(a,cnt-a)
            base=x[:,1:,:].sum(1)
            mismatch=a*(33-base)+(cnt-a)*(1+base)
            if name=='fallback':gain=np.where(cnt<=1,mismatch,gain)
            if name=='expected':gain=mismatch
            gain[checked]=-1
            p=np.argmax(gain,axis=1)
        checked[i,p]=True
        bit=x[i,:,p]
        live&=bit[:,1:]==bit[:,:1]
        rows.append([name,t,int((~live.any(1)).sum()),int((live&~equal).sum()),int((~live&equal).sum()),int(live.sum())])
        if t in (4,6,8):print(rows[-1])
 with open(savefile,'w') as f:csv.writer(f).writerows([['method','reads','targets_without_donors','wrong_donors_left','equal_donors_dropped','donors_left']]+rows)
if __name__=='__main__':
 assert not set(np.load('archive.npz')['key'][:,0])&set(np.load('test.npz')['key'][:,0])
 run('archive.npz','holdout.csv')
 run('test.npz','test.csv')
