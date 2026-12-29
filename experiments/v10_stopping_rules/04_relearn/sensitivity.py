from experiment import *
from functools import lru_cache
costs=(0,1,2,3,4,6,8,12,16)
def worker(p):
    pr,g=p
    return [run(d,PAR,pr,g,account=True) for d in DATA]
def many(items,ds):
    global DATA
    DATA=ds
    if os.name=='posix' and os.environ.get('SERIAL')!='1':
        import multiprocessing as mp
        with ProcessPoolExecutor(4,mp_context=mp.get_context('fork')) as ex:
            return list(ex.map(worker,items,chunksize=5))
    return list(map(worker,items))
def utility(vals,fee):return sum(v-fee*q for v,q,*_ in vals)
def main():
    global PAR
    PAR=tuple(json.loads((OUT/'selected.json').read_text())['D'])
    search=many([(p,None) for p in PROGRAMS],[build(i,'source') for i in range(12)])
    info=[dict(id=i,signal40=utility(v,0),questions=sum(row[1] for row in v)) for i,v in enumerate(search)]
    save('pair_scores.csv',info)
    original=list(csv.DictReader((OUT/'E.csv').open()))
    need(all(utility(v,1)==int(r['score40']) for r,v in zip(original,search)))
    chosen={f:max(range(len(search)),key=lambda i:utility(search[i],f)) for f in costs}
    print(chosen,flush=True)
    programs=sorted(set(chosen.values()))
    val=many([(PROGRAMS[i],g) for i in programs for g in GUARDS],[build(i+100,'source') for i in range(12)])
    rows=[]
    for f,e in chosen.items():
        j=programs.index(e)*len(GUARDS)
        opts=val[j:j+len(GUARDS)]
        g=max(range(len(GUARDS)),key=lambda i:utility(opts[i],f))
        print(f/40,e,PROGRAMS[e],g,GUARDS[g],flush=True)
        rows.append(dict(fee=f/40,patch=e,program=str(PROGRAMS[e]),gate=g,rule=str(GUARDS[g]),tied=sum(utility(s,f)==utility(search[e],f) for s in search),
                         learn40=utility(search[e],f),val_before=utility(opts[0],f),val_after=utility(opts[g],f)))
    save('cost_path.csv',rows)
    # Fixed software plus tie-breaking test with other training orders, no new training cases in K or R.
    frequent=Counter()
    for i in range(12):
        best=max(range(len(search)),key=lambda j:utility(search[j][:i]+search[j][i+1:],1))
        frequent[best]+=1
    print('leave one seed out',frequent)
    save('jackknife.csv',[dict(program=i,times=k) for i,k in frequent.items()])
    methods=set((r['patch'],r['gate']) for r in rows)
    methods.update((i,0) for i in programs)
    global EVAL
    EVAL=sorted(methods)
    summary=[]
    for task in ('source','unseen','poly'):
        for seed in range(1000,1032):
            data=build(seed,task)
            for prog,gate in EVAL:
                counts,when,z=run(data,PAR,PROGRAMS[prog],GUARDS[gate],detail=True)
                hard=counts[1::2];easy=counts[2::2]
                summary.append(dict(task=task,seed=seed,patch=prog,gate=gate,discard=when,n=sum(r[0] for r in counts),ok=sum(r[1] for r in counts),
                  q=sum(r[2] for r in counts),signal=sum(r[4] for r in counts),hard_n=sum(r[0] for r in hard),hard_ok=sum(r[1] for r in hard),
                  easy_n=sum(r[0] for r in easy),easy_open=sum(r[3] for r in easy)))
    save('sweep.csv',summary)
if __name__=='__main__':main()
