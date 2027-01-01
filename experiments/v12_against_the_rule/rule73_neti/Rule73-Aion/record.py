"""A true-orbit pair with the longest W match in the sample file.
Verify separation by freely extending the stored word (no graph needed)."""
import sys
from local import move,distance
if 'generate' in sys.argv:
    with open('wall512.bin','rb') as f,open('record.txt','w') as out:
        for k in (884333,3196140):
            f.seek(k*64)
            print(k,hex(int.from_bytes(f.read(64),'little')),file=out)
def proof(x):
    n=512
    S={x}; yy=[];zz=[];peak=1
    for h in range(183):
        y={v&1 for v in S}
        z={(v>>3)&1 for v in S}
        assert len(y)==1
        if h<=177: assert len(z)==1
        yy.append(y.pop()); zz.append(z.pop())
        if h==182:break
        r=max(n,46)
        S={move(v|(t<<n),r) for v in S for t in range(1<<(r-n))}
        n=r-3
        peak=max(peak,len(S))
    return yy,zz,peak
a,b=[int(x.split()[1],16)for x in open('record.txt')]
assert distance(a^b)==108
A,B=proof(a),proof(b)
assert A[0][:182]==B[0][:182] and A[0][182]!=B[0][182]
assert A[1][:177]==B[1][:177] and A[1][177]!=B[1][177]
print('W107 equal, first difference at 108. z differs at +177, y at +182.',A[0][182],B[0][182],'Peak',A[2],B[2])
if 'generate' in sys.argv:
    for k,W in [(884333,A),(3196140,B)]:
        with open('wall512.bin','rb') as f:
            f.seek(k*64);a=f.read(64*183)[::64]
            assert W[0]==[v&1 for v in a]
            assert W[1][:178]==[(v>>3)&1 for v in a[:178]]
