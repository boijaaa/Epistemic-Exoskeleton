"""Did the receiver ask for help more often when the peer would actually help?
Use both potential outcomes at the same pre-decision states, clustered by seed.
"""
from diagnostics import table,save,OUT,np,N
def compute():
    rows=table('impact.csv')
    out=[]
    for method in ('gain','trial'):
        for teacher in ('H','A'):
            base=[x for x in rows if x['method']==method and x['teacher']==teacher]
            for group in ('all','lower','lower_both','lower_bits'):
                counts=np.zeros((N,2,2),int)
                for r in base:
                    weaker=int(r['own_full'])<int(r['peer_full'])
                    bitweaker=int(r['own_errors'])>int(r['peer_errors'])
                    if not {'all':True,'lower':weaker,'lower_both':weaker and bitweaker,'lower_bits':bitweaker}[group]:continue
                    counts[int(r['seed']),int(int(r['audit_delta'])>0),int(r['selected'])]+=1
                total=counts.sum(0)
                rng=np.random.default_rng(774)
                sampled=counts[rng.integers(0,N,(20000,N))].sum(1)
                def contrast(k):
                    den=k.sum(axis=-1)
                    return 100*k[...,1]/np.maximum(1,den)
                rates=contrast(total)
                means=contrast(sampled)
                ok=(sampled.sum(-1)>0).all(1)
                lower,upper=np.percentile((means[:,1]-means[:,0])[ok],[2.5,97.5])
                out.append([method,teacher,group,*total.ravel(),rates[1],rates[0],rates[1]-rates[0],lower,upper])
    save('targeting.csv','method teacher group no_notselected no_selected yes_notselected yes_selected select_if_positive select_if_nonpositive gap low high',out)
if __name__=='__main__':compute()
