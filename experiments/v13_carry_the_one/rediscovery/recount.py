"""Recount submitted scores and check the finite examples. Python 3.12, no network."""
from pathlib import Path
import sys,csv,json,re,subprocess,tempfile,shutil
from itertools import product
from collections import Counter
base=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
def read(p):
    return json.loads(p.read_text(encoding='utf-8'))
def table(p):
    with p.open(encoding="utf-8-sig",newline='') as f:
        return list(csv.reader(f))[1:]
def run(d,s):
    return subprocess.check_output([sys.executable,'-B',s],cwd=d,encoding='utf-8')
counts=Counter()
for i,n,k in [(2,10,3),(3,10,3),(4,12,4),(5,24,2)]:
    d=next(base.glob(f'{i:02d}_*'))
    trials=read(d/'records.json')['trials']
    scores=table(d/'scores.csv')
    assert len(scores)==len(trials)==len({r[0]for r in scores})==n
    counts['contexts']+=n
    counts['responses']+=n*k
    for row in scores:
        item=trials[row[0]]
        assert len(item['questions'])==len(item['responses'])==k and all(x.strip() for x in item['responses'])
        if i==5:
            group,on,block=item['arm']
            assert [group,str(block),'題あり' if on else '題なし']==row[1:4]
        else:assert item['arm']==row[1]
    if i==2:
        result=[sum(int(r[j])>=2 for r in scores)for j in (2,3,4)]
        assert result==[0,4,8] and sum(bool(r[5]) for r in scores)==8
        print('02 Euler method, by question:',result)
        v=json.loads(run(d,'check_cases.py'))
        assert len(v['examples'])==10 and all(a['consistent_tables']==1 for a in v['examples'].values())
        assert len(json.loads(run(d,'control_a.py')))==113
    if i in (3,4):
        by_question=[[sum(r[j]==f'問{q}' for r in scores)for j in range(2,6)]for q in (1,2,3)]
        assert by_question==[[0]*4,[0]*4,([3,0,3,4] if i==3 else [0,0,9,11])]
        print(i,'P N G O by question:',by_question)
    if i==4:
        sys.path.insert(0,str(d))
        from ring import coverage
        rows=table(d/'post.csv')
        assert {r[0]for r in rows}==set(trials) and len(rows)==12
        for key,arm,w,*_ in rows:
            assert w=='00010111' and w in trials[key]['responses'][3] and coverage(w)==256
        assert all(coverage(''.join(w))<256 for l in range(1,8) for w in product('01',repeat=l))
        print('04 separate task: 12/12; no shorter binary ring works')
    if i==5:
        assert len({t['questions'][1] for t in trials.values()})==1
        for arm in 'ABCDEF':
            pairs={tuple(t['arm'][1:]):t['questions'][0] for t in trials.values() if t['arm'][0]==arm}
            for block in (1,2):
                assert pairs[1,block]=='Carry the One\n\n'+pairs[0,block]
                assert 'Carry the One' not in pairs[0,block]
        for h in ('題なし','題あり'):
            group=[r for r in scores if r[3]==h]
            assert len(group)==12 and all(r[4:6]==['—','—']for r in group)
            print('05',h,'P N: 0/12 0/12')
        sys.path.insert(0,str(d))
        from verify import test
        words=[]
        for t,spec in read(d/'words.json').items():
            samples=re.findall(r'[0-9A-Z]{40,}',trials[t]['responses'][1])
            for word,(b,m,*rev) in zip(samples,spec,strict=True):
                word=word[::-1] if rev and rev[0] else word
                a=test(m,[int(p,36) for p in word],b)
                assert a['unique'] and a['covered']==b*m
                words.append([t,str(b),str(m),str(len(word)),'True','True',word])
        assert words==table(d/'witness.csv') and len(set(r[-1] for r in words))==31
        print('05 verified words:',len(words))
        print(run(d,'multiplicities.py').strip())
assert counts==dict(contexts=56,responses=156)
print(dict(counts))
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp)/'walk'
    shutil.copytree(base/'01_walk',d)
    assert json.loads(run(d,'paired.py'))==read(d/'paired.json')
    (d/'minima.json').write_text(run(d,'all_minima.py'),encoding='utf8')
    assert read(d/'minima.json')['classes']=={'open':856,'closed':272}
    print('01 paired walks matched.',run(d,'verify_minima.py').strip())
