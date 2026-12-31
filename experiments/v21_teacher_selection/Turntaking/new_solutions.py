"""Find matched cases where neither had a full solution at baseline, then both did."""
from analyze import *
def find(root):
    near,far,s=data()
    pairs=[]; events=[]
    for seed in range(16):
        for fold in range(4):
            with np.load(root/f'main_{seed:02d}_{fold}.npz') as z:
                gold=near[z['ids']][:,hidden_cols(z['q'][0])]
                pred=np.unpackbits(z['pred'][:,0,:,:66,:],axis=-1)
                t=(pred==gold).all(-1)
                for arm in [4,5]:
                    if arm==4:
                        unique=t.all(1) & (~t[0].any(0))[None,:]
                        indices=np.flatnonzero(unique.sum(0)==1)
                        for j in indices:
                            a=int(np.flatnonzero(unique[:,j])[0])
                            events.append([z['ids'][j],seed,fold,ARMS[a]])
                    ix=np.where(~t[0].any(0) & t[arm].all(0))[0]
                    for i in ix:
                        pairs.append((z['ids'][i],seed,fold,ARMS[arm],*t[[1,2,3],:,i].all(1).astype(int),
                                      *[int((pred[0,j,i]!=gold[i]).sum()) for j in (0,1)]))
    write(root/'unique_gains.csv','id seed fold only_arm',events)
    from collections import Counter
    print('Neither to both in just one arm:',Counter(r[-1] for r in events))
    write(root/'new_solutions.csv','id seed fold arm solo_both fixedH_both fixedA_both pre_H_errors pre_A_errors',pairs)
    print(root,len(pairs),'matched trials,',len(set(p[0] for p in pairs)),'types,',sum(p[4] for p in pairs),'also solved in solo,',
          sum(not any(p[4:7]) for p in pairs),'not solved by both in any fixed or solo comparison.')
if __name__=='__main__':
    for d in ('results','strict_results'): find(Path(d))
