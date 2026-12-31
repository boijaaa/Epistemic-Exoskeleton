"""Verify the three wider passes, and count the candidates left after all exclusions."""
from pathlib import Path
import csv,sys
from collections import Counter
from math import gcd,lcm
from subprocess import run,PIPE
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
def table(p):
    with (root/p).open() as f:
        return [tuple(r) for r in csv.reader(f)]

def run_batch(words, width,cap,exe):
    out=run([str(exe),str(width),str(cap)],input=''.join(x+'\n' for x in words),
            stdout=PIPE,check=True,text=True).stdout
    return [tuple(line.split(',')) for line in out.splitlines()]

def main():
    if not __debug__:raise RuntimeError('Do not use -O')
    rows=list(csv.DictReader((root.parent/'cases.csv').open()))
    amb=[r for r in rows if r['status']=='ambiguous']
    assert len(amb)==5482
    verdicts={}
    todo=[r['first_clock'] for r in amb]
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'extend'
        if '--full' in sys.argv or '--certify' in sys.argv:
            run(['g++','-std=c++17','-O3',str(root/'extend.cpp'),'-o',str(exe)],check=True)
        for name,width,cap in [('scan',64,10000),('deep',260,60000),('final',640,150000),('special',900,600000)]:
            if name=='special':
                periods={r['first_clock']:int(r['least_period']) for r in amb}
                todo=[x for x in todo if periods[x]%2 or int(verdicts[x][3])>=90]
            saved=table(name+'.csv')
            assert [r[0] for r in saved]==todo
            assert {r[1] for r in saved}<=set(('limit','cycle','empty'))
            def bound(x):
                return 240000 if name=='final' and int(verdicts[x][3])>=60 else cap
            if '--full' in sys.argv:
                check={}
                for c in sorted({bound(x) for x in todo}):
                    group=[x for x in todo if bound(x)==c]
                    for line in run_batch(group,width,c,exe):
                        check[line[0]]=line
                assert [check[x] for x in todo]==saved
            verdicts.update({r[0]:r for r in saved})
            print(name,len(todo),dict(Counter(r[1] for r in saved)))
            todo=[r[0] for r in saved if r[1]=='limit']
        if '--certify' in sys.argv:
            selected=[x for x,r in verdicts.items() if r[1]=='empty']
            assert len(selected)==4125
            fresh=run_batch(selected,900,600000,exe)
            assert fresh==[verdicts[x] for x in selected]
    print('all SCC passes',dict(Counter(r[1] for r in verdicts.values())))
    print('maximum lookahead needed for empty',max(int(r[3]) for r in verdicts.values() if r[1]=='empty'))
    left=[]
    for r in amb:
        x=r['first_clock']
        if verdicts[x][1]=='empty':continue
        q=int(r['least_period'])
        d=lcm(28,q//gcd(q,2))
        f=x[1::2].count('1')*(2*d//len(x))%2
        left.append((q,x,d,f))
    print('removed from 5491',5491-len(left))
    print('excluded',836660-len(left),'remaining',len(left))
    print('newly excluded periods',sorted({int(r['least_period']) for r in rows if r['status'] in ('ambiguous','slow')}-{q for q,*_ in left}))
    print('remaining by least period',sorted(Counter(q for q,*_ in left).items()))
    print('stronger parity constraint',sum(f for *_,f in left))
    print('p,before_parity,removed_by_parity,remaining')
    for p in range(504,1009,28):
        old=[(q,x,d,f) for q,x,d,f in left if p%d==0]
        new=[z for z in old if p%(z[2]*(1+z[3]))==0]
        assert new==[z for z in old if (z[1]*(2*p//len(z[1])))[1::2].count('1')%2==0]
        print(p,len(old),len(old)-len(new),len(new),sep=',')
if __name__=='__main__':main()
