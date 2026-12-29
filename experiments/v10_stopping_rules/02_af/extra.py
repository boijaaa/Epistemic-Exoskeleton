"""Post-hoc, reusing frozen trees; no retraining."""
from learn import *
import csv
if __name__=='__main__':
    trees=json.loads((out/'policies.json').read_text())
    triples=[]
    for m in range(2,5):
        for i,a in enumerate(A):
            w=World('extra',a,tuple(rank[:m]),shared=True)
            triples.append(dict(m=m,id=i,**evaluate('paired',w,trees['paired']['tree'])))
    write('extra.csv',triples)
    for m in range(2,5):print(m,sum(r['correct'] for r in triples if r['m']==m),sum(r['defer'] for r in triples if r['m']==m))
    data=list(csv.DictReader((out/'episodes.csv').open()))
    for p in ['learned','continue','early']:
        g=[r for r in data if r['split']=='stress' and r['policy']==p and r['group'] in ('A3','B2')]
        print(p,Counter(r['final_candidates'] for r in g),sum(int(r['steps']) for r in g))
