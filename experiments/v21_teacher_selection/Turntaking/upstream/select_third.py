"""Optional diagnostic at equal budget: choose the 3rd circuit BEFORE seeing its outputs."""
from fractions import Fraction
from itertools import product
from collections import Counter,defaultdict
from merge import sets, records, local, stream, GP, library, infer, two, score, save

def uncertainty(keys,prefix,choices):
    log,items,_=records(prefix)
    op=local(log,stream(items),GP)
    # With no induced table, default to a uniform draw, not to an unearned library.
    if not op:return 0,{q:0 for q in choices}
    lib=library(op)
    models=infer(prefix,lib)
    if not models:return 0,{q:0 for q in choices}
    unused=sorted(set(keys)-set(''.join(prefix)))
    c=[{**p,**dict(zip(unused,extra))} for p in models for extra in product(lib,repeat=len(unused))]
    # Fewer same-output pairs = larger expected elimination under uniform hypotheses.
    merit={}
    for q in choices:
        a,b=q
        freq=Counter(two(p[a],p[b]) for p in c)
        merit[q]=len(c)**2-sum(n*n for n in freq.values())
    return len(c),merit
def main():
    grp=defaultdict(list)
    for qs,keys in sets():
        for third in qs:
            grp[keys,tuple(x for x in qs if x!=third)].append(third)
    rows=[];agg=Counter()
    for (keys,first),choices in sorted(grp.items()):
        n,merit=uncertainty(keys,first,choices)
        winners=[q for q in choices if merit[q]==max(merit.values())]
        def roles(q):
            x,y,z=first+(q,)
            return len({x[0],y[0],z[0]} & {x[1],y[1],z[1]})
        structural=[q for q in choices if roles(q)==max(map(roles,choices))]
        for q in choices:
            qs=first+(q,)
            log,items,_=records(qs)
            op=local(log,stream(items),GP)
            c=infer(qs,library(op))
            assert c and len(library(op))==16
            a,b=score(keys,c)
            alpha=Fraction(len(choices),len(winners)) if q in winners else Fraction(0)
            beta=Fraction(len(choices),len(structural)) if q in structural else Fraction(0)
            for name,wt in [('passive',Fraction(1)),('wiring',beta),('active',alpha)]:
                for metric,x in dict(weight=1,first=a,total=b,perfect=int(b==24)).items():
                    agg[name,metric]+=wt*x
            rows.append(dict(available=''.join(keys),first=' '.join(first),third=q,prefix_candidates=n,split=merit[q],
                    offered=len(choices),winners=len(winners),selected=int(q in winners),weight=str(alpha),wiring_weight=str(beta),final=b,initial=a))
    assert len(rows)==6300 and agg['passive','total']==25896*3
    assert agg['passive','weight']==agg['active','weight']==6300
    save('choose_third.csv',rows)
    summary=[dict(strategy=rule,prefixes=len(grp),weighted_cases=int(agg[rule,'weight']),
        first_rate=float(agg[rule,'first']/6300/24),final_rate=float(agg[rule,'total']/6300/24),
        perfect_rate=float(agg[rule,'perfect']/6300),weight_without_library=sum(r['prefix_candidates']==0 for r in rows))
        for rule in ('passive','wiring','active')]
    print(summary)
    save('selection.csv',summary)
if __name__=='__main__':main()
