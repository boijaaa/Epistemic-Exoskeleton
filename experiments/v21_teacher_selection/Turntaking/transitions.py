"""Before/after comparisons for the same withheld outputs. Do not pool the two starting orders as independent replications."""
from analyze import *
def transitions(root):
    near,far,folds=data()
    rows=[]
    for seed in range(SEEDS['main']):
        for f in range(4):
            with np.load(root/f'main_{seed:02d}_{f}.npz') as x:
                test=np.vstack([near[x['ids']],far])
                q=x['q'][0]
                truth=test[:,hidden_cols(q)]
                raw=score(np.unpackbits(x['pred'][:,0],axis=-1),truth).astype(bool)
                for dataset,part in [('near',raw[:,:66]),('xor',raw[:,66:])]:
                    for first in 'HA':
                        after=part[ARMS.index('alt'+first)]
                        for control in ['pre','solo','fixedH','fixedA','block'+first]:
                            before=part[ARMS.index(control)]
                            for j,metric in enumerate(['H','A','both']):
                                a,b=before[:,j],after[:,j]
                                rows.append([dataset,seed,f,first,control,metric,len(a),int((~a&b).sum()),int((a&~b).sum()),
                                    int((a&b).sum()),int((~a&~b).sum()),int((before[:,7]&after[:,2]).sum())])
    write(root/'transitions.csv','test seed fold first control metric N newly_solved lost retained unsolved neither_to_both',rows)
    for dom in ['near','xor']:
        for comp in ['pre','solo','fixedH','fixedA','block']:
            print(dom,comp,np.array([np.sum([r[6:] for r in rows if r[0]==dom and r[4].startswith(comp) and r[5]==k],axis=0) for k in ['H','A','both']]))
if __name__=='__main__':transitions(Path('results'))
