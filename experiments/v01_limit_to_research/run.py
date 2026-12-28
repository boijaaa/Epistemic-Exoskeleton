import random,csv,statistics,itertools
U=(1<<256)-1
X={sum(1<<i for i in range(256) if i>>j&1):f'x{j}' for j in range(8)}
def expand(pool):
    out={}
    for a,b in itertools.combinations(pool,2):
        for c,op in [(a&b,'&'),(a|b,'|')]:
            if c not in pool:out.setdefault(c,f'({pool[a]}{op}{pool[b]})')
    return out
def run(train,avail,y,mode,r):
    pool=dict(X)
    err=lambda h:((h^y)&train).bit_count()
    h=min(pool,key=err)
    log=[]
    for step in range(2):
        if not err(h):break
        if mode=='offline':
            pool.update(expand(pool))
            h=min(pool,key=err)
            continue
        gen=expand(pool) if mode!='fixed' else {}
        options=gen or {a:n for a,n in pool.items() if a!=h}
        alt=r.choice(list(options)) if mode=='random' else min(options,key=err)
        # Fresh questions, disagreement first, then fill at random.
        qs=sorted(avail,key=lambda i:((alt^h)>>i)&1,reverse=True)[:6]
        probe=sum(1<<i for i in qs)
        avail=[i for i in avail if i not in qs]
        old=((h^y)&probe).bit_count()
        new=((alt^y)&probe).bit_count()
        accept=new<old and err(alt)<err(h)
        log.append([pool[h],err(h),options[alt],err(alt),qs,old,new,accept])
        if accept:h=alt
        if gen:pool.update(gen)
        train|=probe
        if mode=='fixed':h=min(pool,key=err)
    return h,log
rows=[]
for seed in range(200):
    r=random.Random(seed)
    a,b,c=r.sample(list(X),3)
    ids=r.sample(range(256),256)
    tr=sum(1<<i for i in ids[:32])
    test=sum(1<<i for i in ids[128:])
    for kind,y in [('single',a),('pair',a&b),('nested',(a&b)|c),('xor',a^b)]:
        for mode in ['fixed','random','linked','offline']:
            h,log=run(tr,ids[32:128],y,mode,random.Random(seed))
            rows.append([seed,kind,mode,X[a],X[b],X[c],1-((h^y)&test).bit_count()/128,h==y,len(log),sum(x[-1] for x in log),log])
with open('results.csv','w') as f:
    w=csv.writer(f);w.writerow('seed kind mode a b c heldout_accuracy exact256 rounds accepted trace'.split());w.writerows(rows)
for key,g in itertools.groupby(sorted(rows,key=lambda x:x[1:3]),key=lambda x:x[1:3]):
    g=list(g)
    print(key,statistics.mean(x[6] for x in g),*[sum(x[i] for x in g) for i in [7,8,9]])
print(next(x for x in rows if x[1]=='nested' and x[2]=='linked' and x[7] and x[9]==2))
