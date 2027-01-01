"""Explicit prehistory of a whole family. The starting rows vary with q."""
from realchain import advance
from peel import F
from twelve import tick
P='120010101002';B='120002'
U='102000111021112011100020'
T=('100120010000','100010000000')
def iter2(s,n):
    for _ in range(n):s=advance(s)
    return s
def prefix(q):
    r=12*q+16
    return (U*(r//24+1))[:r]+T[q%2]
def physical(s):
    # Realize one update of an arbitrary abstract clock row.
    a=''.join(tick(x,y,z) for x,y,z in zip(s[1]+s,s,s[1:]))
    return ''.join(str(int(x!='0'))+str(int(y==z=='0')) for x,y,z in zip(a,s,s[1:]))
def rule(w):
    return ''.join('1'if a+b+c in ('000','011','110')else'0' for a,b,c in zip(w[1]+w,w,w[1:]))
def proof():
    assert U[1:]==U[:0:-1] and len(U)==24
    from itertools import product
    assert ''.join(tick(x,y,z)for x,y,z in zip(U[1]+U,U,U[1:]))[:4]=='0112'
    assert all(advance('0'+''.join(w))!='0112' for w in product('012',repeat=4))
    print('No symmetric two-tick past of the constructed clock prefix 0112.')
    r=U
    for _ in range(22):
        r=''.join(F(r[i-1]+r[i]+r[(i+1)%len(r)])for i in range(len(r)))
    assert r==P*2
    for phase in (0,1):
        edge=12*phase-6
        a=''.join(U[i%24]for i in range(edge-22,edge+22))+T[phase]
        for _ in range(22):a=advance(a)[1:]
        assert a==P[-6:]+B
        print('edge',phase,a)
    for q in [0,1,2,3,4,5,10,100]:
        s=prefix(q);z=iter2(s,22)
        assert z==P*q+B
        assert iter2(z,3)=='100'*(4*q)+'101'
        row=physical(s+'1'*40)
        for _ in range(51):row=rule(row)
        k=12*q+1
        assert row.startswith('10'*k+'00')
        row=rule(row)
        assert row.startswith('0'*(2*k)+'1')
        print('q',q,'width',4*k-1)
if __name__=='__main__':proof()
