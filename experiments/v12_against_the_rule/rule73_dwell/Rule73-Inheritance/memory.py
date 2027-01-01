"""Conditional alternatives to arbitrarily late right-special factors."""
from periodic import words,lift
from pathlib import Path
def allowed(d):
    v=['']
    for k in range(d):v=[w+b for w in v for b in '01' if not (w+b).endswith(('000','11','10101'))]
    return v
def distinct(w,d):
    return len({(w*(d+1))[i:i+d]for i in range(len(w))})==len(w)
def test(d):
    a=len(allowed(d))
    inp=[w for p in range(1,a+1) for w in words(p) if distinct(w,d)]
    out=[w for w in inp if lift(w,110)[:2][1]]
    print('d, number of states, simple cycles, survivors',d,a,len(inp),out,flush=True)
    return out
if __name__=='__main__':
    assert test(15)==['10010']
    print('d=17 check')
    test(17)
    y=Path('words.bin').read_bytes().translate(bytes(48+(i&1) for i in range(256))).decode()
    V=y[534350:534350+254]
    s='100100101001010010'
    w=s*3
    assert distinct(s,17) and not distinct(s,16)
    for k in (16,17):
        A={}
        for i in range(18):A.setdefault(w[i:i+k],set()).add(w[i+k])
        splits=[u for u in A if len(A[u])==2]
        assert splits==([V[-16:]] if k==16 else [])
        print('p=18, k=',k,'possible splits',splits)
