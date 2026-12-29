"""Repeat the main counts from raw rows and enumerate all subsets a second way."""
import csv,gzip,subprocess,json,sys
from collections import Counter
import independent
from guard import ROOT,inspect_bundle,ROMAN
from experiment import blocks,case

def read(name):
    with (ROOT/'results'/(name+'.csv')).open(encoding='utf-8') as f:return list(csv.DictReader(f))
def check():
    n=0;counts=Counter()
    for (g,k),block in blocks().items():
        for d in (1,2):
            build=case(g,k,d,block)
            c=build(0);s=build(0,True)
            assert not independent.run(c)['flags']
            assert not inspect_bundle(s)['flags']
            diff=c['report']['delta']
            assert s['report']['delta']==-diff
            assert bool(independent.run(s)['flags'])==bool(diff)
            n+=int(bool(diff))
    print('Recomputed 20,603 rows x 4 traces from seed and witness. Misses using shared inputs:',n,'caught by independent reading:',n)
    assert n==54
    freq=Counter()
    keys=set()
    with gzip.open(ROOT/'results'/'cases.csv.gz','rt',encoding='utf-8') as f:
        for r in csv.DictReader(f):
            k=r['dataset'],r['block'],r['depth'],r['defects']
            assert k not in keys
            keys.add(k)
            fmask=int(r['defects']);alarm=int(r['alerts'])
            x,y=int(r['true_delta']),int(r['shown_delta'])
            wrong=x*int(r['used_n'])!=y*int(r['full_n'])
            assert wrong==bool(int(r['wrong_value']))
            assert (x*y<0)==bool(int(r['reversed']))
            freq[alarm,wrong,x*y<0,fmask!=0]+=1
    assert len(keys)==65536
    config=read('configurations')
    assert len({int(r['active']) for r in config})==1024
    for r in config:
        m=int(r['active'])
        subset=[(n,a,b,e) for (alarms,a,b,e),n in freq.items() if not alarms&m]
        actual=[sum(s) for s in zip(*[(n,n*a,n*b,n*e) for n,a,b,e in subset])]
        assert actual==[int(r[k]) for k in ['reports','numerical_error','reversed','defective']]
    print('All 1,024 configurations matched by direct mask intersection. All 65,536 IDs unique.')
    for letter in 'ab':
        path=ROOT/'pilot'/letter
        b=subprocess.check_output([sys.executable,'analysis.py'],cwd=path,text=True)
        assert b==(path/'output.txt').read_text(encoding='utf-8')
        lines=[line for line in b.splitlines() if 'row mean & CI' in line or 'simultaneous bounds, equal seed' in line]
        for g,offset in [('test',0),('transfer',3)]:
            pairs=[r for r in read('blocks') if r['dataset']==g]
            num=[sum(int(r['delta']) for r in pairs if int(r['depth'])==depth) for depth in (1,2)]
            cases=sum(int(r['n']) for r in pairs if r['depth']=='1')
            for j,v in enumerate(num+[num[1]-num[0]]):
                mark='row mean & CI' if letter=='a' else 'simultaneous bounds, equal seed'
                value=float(lines[offset+j].split(mark)[1].split()[0])
                assert abs(value-100*v/cases)<0.0000051,(value,v,cases)
    print('Both agent scripts and six estimates per script reproduced.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    check()
