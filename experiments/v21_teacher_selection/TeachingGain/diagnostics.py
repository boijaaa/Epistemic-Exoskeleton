"""Aggregate assigned roles, paired changes and selection precision. No retraining."""
from analysis import *
def table(name):
    with open(OUT/name,encoding='utf8') as f:return list(csv.DictReader(f))
def main():
    roles=table('roles.csv')
    counts=[]
    for arm in ARMS[1:]:
        rows=[r for r in roles if r['method']==arm]
        a=np.array([[int(r[k]) for k in ['H','A','solo','direct_switch','role_change']] for r in rows])
        v=a.sum(0); n=int(v[:3].sum())
        counts.append([arm,n,*v,*list(100*v[:3]/n),int((a[:,0]>0).sum()),int((a[:,1]>0).sum())])
    save('assignment.csv','method exposures H A solo direct_switch role_change H_pct A_pct solo_pct runs_H runs_A',counts)
    entries=table('impact.csv')
    detail=[];dyn=[];timing=[]
    for method in ['gain','trial']:
        for t in ['H','A']:
            base=[r for r in entries if r['method']==method and r['teacher']==t]
            assert len(base)==N*4*LESSONS
            a=np.array([[int(r[k]) for k in ['selected','own_full','peer_full','own_errors','peer_errors','validation_delta','audit_delta','update','seed','fold']] for r in base])
            sel,own,peer,om,pm,val,d,update,seed,fold=a.T
            low=own<peer
            for b in range(4):
                mask=(update>60*b)&(update<=60*(b+1))
                dyn.append([method,t,b*60+1,b*60+60,int(sel[mask].sum()),int((sel*low)[mask].sum()),int((sel*d)[mask].sum())])
            # Same-state reference: preserve each count in each 20-step block.
            s0=sel.reshape(N,4,12,20)
            d0=d.reshape(N,4,12,20)
            total=(s0*d0).sum((1,2,3));chance=(s0.mean(-1)*d0.sum(-1)).sum((1,2))
            timed=(total-chance)*100/(4*LESSONS*33)
            timing.append([method,t,*paired(timed),int((timed>0).sum())])
            for label,mask in [('lower',low),('lower_both',low&(om>pm)),('bit_lower',om>pm),('all',update>0)]:
                for s in [0,1]:
                    m=mask&(sel==s)
                    if not m.any():continue
                    detail.append([method,t,label,s,mask.sum(),m.sum(),int((m&(d>0)).sum()),int((m&(d<0)).sum()),int((m&(d==0)).sum()),
                               int(d[m].sum()),int((mask&(d>0)).sum()),int((m&(d>0)&(val>0)).sum())])
    save('eligibility.csv','method teacher lower_definition selected eligible n improves hurts tied net total_improves val_and_audit_up',detail)
    save('phases.csv','method teacher start end count lower_count net_items',dyn)
    save('timing.csv','method teacher gain_per_round_pp low high up',timing)
    examples=[]
    for t in ['H','A']:
        for positive in [True,False]:
            for r in entries:
                if r['method']=='gain' and r['teacher']==t and r['selected']=='1' and int(r['own_full'])<int(r['peer_full']) and int(r['own_errors'])>int(r['peer_errors']) and int(r['validation_delta'])>0 and int(r['audit_delta'])*(1 if positive else -1)>0:
                    examples.append(list(r.values()))
                    break
    save('examples.csv',' '.join(entries[0]),examples)
    for e in examples:print(e)
if __name__=='__main__':main()
