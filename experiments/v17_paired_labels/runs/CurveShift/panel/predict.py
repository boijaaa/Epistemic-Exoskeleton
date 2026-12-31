"""Freeze predictions from x only, then compare with optional labels."""
import json
import math
import sys
from fractions import Fraction as F

CUT = 3.5


def rows(x):
    if isinstance(x, dict):
        x = x["x"]
    result = sorted((int(p), int(b), F(c), int(d), int(e)) for p,b,c,d,e in x)
    if not result or any(p <= 1 or b <= 0 or not (0 <= c < 1) or e <= 0
                         for p,b,c,d,e in result):
        raise ValueError("Invalid input row")
    return result


def quantities(x):
    a = rows(x)
    r = [(c+d)/(b*b) for p,b,c,d,e in a]
    D = math.lcm(*[(e*v).denominator for v,(*_,e) in zip(r,a)])
    ell = D // (D & -D)
    w = [math.log(p) for p,*_ in a]
    R = 2*ell*math.fsum(z*float(v) for z,v in zip(w,r))/math.fsum(w)
    N = [2*ell*e*v for v,(*_,e) in zip(r,a)]
    plausible = ell > 2 and D in (ell, 2*ell) and all(2*b < ell for _,b,*_ in a)
    return dict(ell=ell, identified=plausible, R=R, r=list(map(str,r)),
                N=list(map(str,N)), y=int(R<CUT) if plausible else None)


def predict(x):
    return quantities(x)["y"]


def translate(x, sign=1):
    return sorted((p,b,c,d+sign*b*b,e) for p,b,c,d,e in rows(x))


def predict_pair(pair):
    a,b = [rows(x) for x in pair]
    lo = int(sum(t[3] for t in a)>sum(t[3] for t in b))
    L,H = (a,b) if lo==0 else (b,a)
    v = [quantities(a),quantities(b)]
    l,h = v[lo],v[1-lo]
    restored = translate(H,-1)==L
    same = sorted((p,b,c,e) for p,b,c,d,e in L)==sorted((p,b,c,e) for p,b,c,d,e in H)
    return dict(low=lo, same=same, restored=restored,
                delta_ok=l['ell']==h['ell'] and math.isclose(h['R']-l['R'],2*l['ell'],abs_tol=1e-10),
                high_prediction=0, predictions=[j['y'] for j in v], states=v)


def check(data):
    results = [predict_pair(z) for z in data]
    count = dict(pairs=len(data), labels=0, matched=0, unclassified=0,
                 high_labels=0, high_correct=0, low_success=0)
    for k in ('same','restored','delta_ok'):
        count[k] = sum(z[k] for z in results)
    for i,(p,z) in enumerate(zip(data,results)):
        for j,(rec,yp) in enumerate(zip(p,z['predictions'])):
            count['unclassified'] += yp is None
            if isinstance(rec,dict) and rec.get('y') is not None:
                y = int(rec['y'])
                count['labels'] += 1
                count['matched'] += y==yp
                if j!=z['low']:
                    count['high_labels'] += 1
                    count['high_correct'] += y==0
                else:
                    count['low_success'] += y
    return dict(summary=count, pairs=results)


if __name__=='__main__':
    with open(sys.argv[1] if len(sys.argv)>1 else 'input.json') as f:
        out = check(json.load(f))
    if len(sys.argv)>2:
        with open(sys.argv[2],'w') as f:
            json.dump(out,f,indent=2)
    print(json.dumps(out['summary']))
