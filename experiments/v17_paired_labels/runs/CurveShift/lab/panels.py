from pathlib import Path
import json,random
from fractions import Fraction
P=Path(__file__).resolve().parents[1]
def read(s): return json.loads((P/'data'/s).read_text())
def make():
    data=read('test.json'); real=read('test_hidden.json')
    truth=read('budget.json')['records']
    rng=random.Random(116312)
    ids=[[t['id'] for t in truth if t['passes'][-1]==j] for j in [0,1]]
    for g in ids:rng.shuffle(g)
    assert list(map(len,ids))==[458,42]
    cols=list(range(5));rng.shuffle(cols)
    for split,ns in [('input',ids[0][:30]+ids[1][:30]),('reserve',ids[0][30:]+ids[1][30:])]:
        rng.shuffle(ns)
        public=[];labels=[]
        for k in ns:
            case=next(r for r in truth if r['id']==k)
            rows=data[k]['x']
            pair=[]; mapping=[]
            order=list(range(2));rng.shuffle(order)
            for u in order:
                z=[]
                for row,(l,a,r) in zip(rows,real[k]):
                    m,p,g,j,e=row
                    assert Fraction(g)+int(m)==Fraction(a*int(j)**2,2*l*int(e))
                    z.append([str(int(m)+u*int(j)**2),p,g,j,e])
                a=list(range(len(z)));rng.shuffle(a)
                pair.append({'x':[[z[t][j] for j in cols] for t in a],
                             'y':[case['passes'][-1],case['shifted']][u]})
                mapping.append(a)
            public.append(pair);labels.append([k,order,mapping])
        out=P/('panel' if split=='input' else 'data')
        (out/(split+'.json')).write_text(json.dumps(public,separators=(',',':')))
        (P/'data'/(split+'_index.json')).write_text(json.dumps(dict(columns=cols,pairs=labels)))
if __name__=='__main__':make()
