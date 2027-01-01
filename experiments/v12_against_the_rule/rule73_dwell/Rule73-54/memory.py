import numpy as np
from inspect_cases import simulate,save,W,H,S
def main():
    data=np.load('audit.npz')
    y=np.unpackbits(data['y'])
    w=data['w371']
    assert np.array_equal(w>>10,y[343:343+len(w)]) and not np.any(w%1024)
    stats=[]; lst=[]
    for name,start in [('old',0),('hold',S)]:
        votes=data[name+'_votes']>>10
        z=data[name+'_probe']
        assert np.array_equal(w[start:start+len(z)]>>10,z>>2)
        alert=votes.max(axis=1)!=votes.min(axis=1)
        prior=np.r_[False,alert[:-1]]
        use=alert|prior
        truth=y[start+H:start+H+len(z)]
        inds=np.flatnonzero(use)
        examples={int(i):int(f'{int.from_bytes(row.tobytes(),"little"):01088b}'[::-1],2) for i,row in zip(data[name+'_indices'],data[name+'_examples'])}
        chosen=[]
        for d in range(29):
            base=votes[:,1]
            b=base.copy()
            if d:
                for i in inds:b[i]=simulate(examples[i],H+d)[H]&1
            if d==28: assert np.array_equal(b[use],z[use]>>2)
            stats.append([name,d,int(use.sum()),int((b!=truth).sum()),int(((b==truth)&(base!=truth)).sum()),int(((b!=truth)&(base==truth)).sum())])
            if d in (16,17,18,21):chosen.append(b[inds])
        for j,i in enumerate(inds):lst.append([name,i+start,int(alert[i]),int(prior[i]),base[i],truth[i],*(c[j]for c in chosen)])
        print(name,'trigger',len(inds),'missed',np.sum(~use&(base!=truth)), 'zero-at',[r[1]for r in stats if r[0]==name and not r[3]])
    save('memory_widths','sample extra_cells n_triggers endpoint_errors fixed new_errors',stats)
    save('memory_triggers','sample m current_alert prior_alert original actual plus16 plus17 plus18 plus21',lst)
if __name__=='__main__':main()
