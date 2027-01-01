"""A direct finite verification for the inner wall bit y_m of single-seed Rule 73.

Uses the known wall_has, W_big and odd_cells in
https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v12_against_the_rule/wall73.lean
Python 3 only. No precomputed trajectory required.
"""

def step(s):
    return ''.join(str((73 >> int(s[i:i+3], 2)) & 1) for i in range(len(s)-2))

def suffix(m):
    s = '0'*128+'1'+'0'*128
    for _ in range(7*m+3):
        s = step(s)
    i = 128-(7*m+3)+4*m-4
    return s[i-18:i]

def forward(s):
    # Positions a-21 through a-19, where a=4m-4. Odd black sites
    # require each known neighbor black. Orientation is left to right.
    for a in ['000','010','110','011','111']:
        if a[-1]=='1' and s[0]=='0':
            continue
        w = a+s+'10000000101'
        for _ in range(7):
            w = step(w)
        assert len(w)==18
        yield w

def graph():
    todo = [suffix(4)]
    g = {}
    while todo:
        s = todo.pop()
        if s in g:
            continue
        g[s] = set(forward(s))
        todo.extend(g[s])
    assert len(g)==538
    # Before m=4 the outer word is not assumed. Verify those four
    # edges independently using the original trajectory.
    assert all(suffix(m+1) in g[suffix(m)] for m in range(4))
    return g

def witness():
    # Arbitrary-precision two's-complement integer for the right half.
    # A left shift supplies cell -1 via the exact mirror at the origin.
    z = 1
    bits = ''
    for t in range(7*(5775+21)+4):
        if t%7==3:
            bits += str((z>>abs(4*(t//7)-5)) & 1)
        l, r = (z<<1)|((z>>1)&1), z>>1
        z = ~(l|z|r) | (z & (l^r))
    assert bits[5775:5775+22]=='100'*7+'1'
    assert bits[8:8+23].count('1')==8 and bits[:5].count('1')==2
    print('First seven consecutive 3-gaps start at m =',bits.index('100'*7+'1'))
    print('23-bit example at m=8:',bits[8:8+23])
    print('5-bit example at m=0:',bits[:5])

def main():
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    g = graph()
    print('States, edges:',len(g),sum(map(len,g.values())))
    lo = hi = {s:0 for s in g}
    for n in range(1,24):
        lo = {s:int(s[-1])+min(lo[t] for t in g[s]) for s in g}
        hi = {s:int(s[-1])+max(hi[t] for t in g[s]) for s in g}
        print(n,min(lo.values()),max(hi.values()))
        if n==5:
            assert max(hi.values())==2
        if n==23:
            assert min(lo.values())==8
    witness()

if __name__=='__main__':
    main()
