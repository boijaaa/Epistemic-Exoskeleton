from structure import save
import numpy as np
def extra(data):
    y=np.unpackbits(data['y'])
    res=[]
    for name,start,n in [('old',0,823200),('hold',823543,500000)]:
        v=data[name+'_votes'];p=v>>10
        truth=y[start+343:start+343+n]
        b=p[:,1];z=data[name+'_probe']
        x329=z&1; x315=(z>>1)&1; x371=(z>>2)&1
        bad=b!=truth
        flag=p.max(axis=1)!=p.min(axis=1)
        for label,alert in [('five',flag),('329',x329!=b),('315',x315!=b),('five+329',flag|(x329!=b)),('five+315',flag|(x315!=b)),('all',flag|(x315!=b)|(x329!=b)),('always',np.ones(n,bool))]:
            pred=np.where(alert,x371,b); error=pred!=truth
            miss=(bad&~alert).sum()
            res.append([name,label,int(alert.sum()),int((bad&alert).sum()),miss,int((~bad&alert).sum()),int(error.sum()),int((error&~bad).sum())])
            print(res[-1])
        print('bad 371',np.where(x371!=truth)[0][:30])
    save('warnings','sample rule alerts caught missed false_alerts errors_after_extra28 new_errors',res)
if __name__=='__main__':
    extra(np.load('audit.npz'))
