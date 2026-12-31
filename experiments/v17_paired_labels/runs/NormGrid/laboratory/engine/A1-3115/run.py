"""$A1, matched replays and checkpoint tests. Run with Python >=3.10."""
from pathlib import Path
from itertools import combinations
import random, csv, json, sys, platform
from collections import Counter
import numpy as np
import history_check as h
from selectors_a1 import engines, PAIRS
OUT=Path(__file__).resolve().parent/'results'
OUT.mkdir(exist_ok=True)
N=480
ALL=(1<<N)-1
def ids(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def bits(items):return sum(1<<i for i in items)
BIT=[[bits(i for i,a in enumerate(h.ANS) if a[j]==v) for v in (0,1)] for j in range(32)]
AID=[int(''.join(map(str,a)),2) for a in h.ANS]
EQUIV=[bits(i for i,a in enumerate(h.ANS) if a==b) for b in h.ANS]
def rejection(proposals):
    m=ALL
    for p in proposals: m &= ~EQUIV[p]
    return m
def coord(p,q,prev):
    """Compile a selection into coordinate inequalities. Does not take any target."""
    ans=h.ANS[p]
    r=h.COMMON[q][ans[q]]
    prohibited=[k for k in h.INFORMATIVE if
       (k not in prev and (q in prev or h.COMMON[k][ans[k]]<r))
       or (q in prev and h.COMMON[k][ans[k]]<r)]
    return {k:1-ans[k] for k in prohibited}
def merge(parts):
    out={}
    for d in parts:
        for k,v in d.items():
            assert out.get(k,v)==v
            out[k]=v
    return out
def rep(fixed):return ''.join(str(fixed.get(i,'*')) for i in range(32))
def decode(s):
    m=ALL
    for i,x in enumerate(s):
        if x!='*':m&=BIT[i][int(x)]
    return m
def hull(m):
    assert m
    return ''.join('*' if (m&x and m&y) else ('0' if m&x else '1') for x,y in BIT)
def trace(pool, prior, used, style, replay, draws, referee):
    # prior and used have lost their order and pairing after the checkpoint.
    pool=list(ids(pool)); seen=list(prior); used=set(used)
    guesses=[]; hints=[]
    for step,(u,v) in enumerate(draws,6):
        p=h.choose(pool,seen,style,u); guesses.append(p)
        won,q=referee(p,v,used,step)
        if won:return (step,tuple(guesses),tuple(hints))
        if step==8:break
        pool=h.narrow(pool,p,q,used,replay)
        assert pool
        used.add(q); hints.append(q); seen.append(p)
    return (0,tuple(guesses),tuple(hints))
def judge(target):
    def oracle(p,v,used,step):
        if h.ANS[p]==h.ANS[target]:return True,None
        if step==8:return False,None
        places=h.conspicuous(p,target,used)
        return False,places[int(len(places)*v)]
    return oracle
def write(name,rows):
    with (OUT/(name+'.csv')).open('w',newline='',encoding='utf-8') as f:
        d=csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        d.writeheader();d.writerows(rows)
def fmt(arr):return ' '.join(map(str,arr))
def keypair(pair):return ''.join(str(i+1) for i in pair)
def patterns(m):return len({AID[i] for i in ids(m)})
def setup(ps,qs):
    # No target access. Compute original match and direct replay, separately.
    public=sorted(ps); reported=sorted(set(qs))
    fixed=merge({q:h.ANS[p][q]} for p,q in zip(ps,qs))
    valid=rejection(public)
    M=valid&decode(rep(fixed))
    chunks=[coord(p,q,set(qs[:i])) for i,(p,q) in enumerate(zip(ps,qs))]
    pool=list(ids(M))
    for i,(p,q) in enumerate(zip(ps,qs)):
        pool=h.narrow(pool,p,q,qs[:i],True)
    R=bits(pool)
    # The two encodings are independently computed, one from direct
    # replay's candidates; the other uses only recorded feedback.
    mask=rep(merge([fixed,*chunks]))
    H=hull(R)
    assert decode(mask)&valid==R==decode(H)&valid
    assert decode(hull(M))&valid==M
    eliminated=tuple(M&~decode(rep(d)) for d in chunks)
    def reduce_pair(i,j):return M&~(eliminated[i]|eliminated[j])
    n=M.bit_count()
    a=tuple(c.bit_count() for c in eliminated)
    b=tuple((eliminated[i]&eliminated[j]).bit_count() for i,j in PAIRS)
    (s,nl),scores=engines(n,a,b)
    P={k:reduce_pair(*k) for k in PAIRS}
    least=6;optimal=0
    for k in range(6):
        for ii in combinations(range(5),k):
            t=M
            for i in ii:t &= ~eliminated[i]
            assert t&R==R
            if t==R:
                least=min(least,k)
                if k==2:optimal+=1
    assert (P[nl]==R)==(least<=2)
    return public,reported,M,R,H,mask,valid,fixed,s,nl,P,least,optimal,a,b,scores
def main():
    rng=random.Random(1227); rg=random.Random(3115)
    rows=[]; tests=[]; scoresheet=[]; sample={}
    styles=['any','near','far','wiring_far']
    for hid,(kind,target,ps,qs) in enumerate(h.scenarios(2500)):
        draws=[(rng.random(),rng.random()) for _ in range(3)]
        prior,used,M,R,H,mask,valid,fixed,s,nl,P,least,opt,a,b,scores=setup(ps,qs)
        assert (R>>target)&1
        rnd=rg.choice(PAIRS)
        info=dict(id=hid,initial=kind,target=target,proposals=fmt(ps),feedback=fmt(qs),
                  reported_set=fmt(used),draws=fmt(x for d in draws for x in d),
                  match=M.bit_count(),replay=R.bit_count(),match_pattern=patterns(M),
                  replay_pattern=patterns(R),match_mask=rep(fixed),compiled=mask,
                  response_hull=H,log2_box=H.count('*'),extra_without_rejections=(decode(H)&~R).bit_count(),
                  compiled_extra_no_rejections=(decode(mask)&~R).bit_count(),
                  reasons_added=32-mask.count('*')-len(fixed),min_reasons=least,
                  pairs_exact=opt,sie=keypair(s),nl_sie=keypair(nl),random=keypair(rnd),
                  different_pair=int(s!=nl),strict_gain=int(P[nl].bit_count()<P[s].bit_count()))
        rows.append(info)
        if P[s]!=R and P[nl]==R and 'gain' not in sample:
            sample['gain']={**info,'match_ids':list(ids(M)),'replay_ids':list(ids(R)),
                 'SIE_ids':list(ids(P[s])),'NL_SIE_ids':list(ids(P[nl])),
                 'rejected_by_reason':a,'overlap_by_pair':dict(zip(map(keypair,PAIRS),b))}
        if M!=R and R.bit_count()<=3 and 'small' not in sample:
            sample['small']={**info,'replay_ids':list(ids(R))}
        for k,(i,j) in enumerate(PAIRS):
            scoresheet.append(dict(id=hid,pair=keypair((i,j)),removed_i=a[i],removed_j=a[j],
                overlap=b[k],pool=P[i,j].bit_count(),exact=int(P[i,j]==R),
                sie=scores[k][0],nl_sie=scores[k][1]))
        conds={'match':M,'direct':R,'split_keep':decode(H)&rejection(prior),
            'compiled':decode(mask)&rejection(prior),'drop_reasons':decode(hull(M))&rejection(prior),
            'random2':P[rnd], 'first2':P[0,1], 'SIE2':P[s],'NL_SIE2':P[nl]}
        oracle=judge(target)
        for mode,m in conds.items():
            assert (m&R)==R and (m&M)==m
            line=dict(id=hid,initial=kind,mode=mode,pool=m.bit_count(),
                      patterns=patterns(m),exact=int(R==m),extra=m.bit_count()-R.bit_count())
            for style in styles:
                # Only "match" uses no selection rule at steps 6 and 7.
                # drop_reasons is the matched late-replay control.
                out=trace(m,ps if mode=='direct' else prior,qs if mode=='direct' else used,
                          style,mode!='match',draws,oracle)
                if mode=='direct':
                    if style=='any':saved={}
                    saved[style]=out
                if mode in ['compiled','split_keep']:assert out==saved[style]
                line[style]=out[0]
                line[style+'_guesses']=fmt(out[1]);line[style+'_hints']=fmt(out[2])
            tests.append(line)
    assert len(rows)==4857
    write('histories',rows);write('runs',tests);write('engine_scores',scoresheet)
    (OUT/'examples.json').write_text(json.dumps(sample,indent=2)+'\n',encoding='utf-8')
    (OUT/'versions.json').write_text(json.dumps({'python':platform.python_version(),'numpy':np.__version__,
              'cache':str(engines.cache_info())},indent=2)+'\n')
    print(len(rows),engines.cache_info(),Counter(r['min_reasons'] for r in rows),flush=True)
    print('Saved observations. Run audit.py for aggregate validation.')
if __name__=='__main__': main()
