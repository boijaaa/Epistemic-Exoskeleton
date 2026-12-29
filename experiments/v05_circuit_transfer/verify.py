"""Run from unpacked directory. --full also reconstructs the complete joint results in a fresh folder."""
from pathlib import Path
from collections import Counter,defaultdict
from fractions import Fraction
import argparse,csv,sys,subprocess,tempfile,shutil,json
from itertools import permutations,product
import gate_audit as audit
from merge import SYS,GP,trained,online

R=Path(__file__).resolve().parent
def read(file):
    with (R/'results'/file).open(encoding='utf8') as f:return list(csv.DictReader(f))
def check_program():
    # Reference equations in the original v0.4 audit, independent of compiled programs.
    for program in [SYS,GP]:
        table=online.compile_program(program)
        for p,e,x,w in product([0,1],[0,1],[0,1],range(-12,13)):
            d=e*x*(2*p-e) if program==SYS else e*(p-1+p-p*x+p)*(2*x-1)
            assert int(table[p,e,x,w+12])==max(-12,min(12,w-d))
    for r in read('witnesses.csv'):
        w=[0,0]
        for x,y in zip(map(int,r['signal']),map(int,r['desired'])):
            p=int(w[0]+x*w[1]>0)
            if p!=y:
                w=[max(-12,min(12,j-((3-z)*p-1)*(2*z-1))) for j,z in zip(w,[1,x])]
        assert r['suggested']==str(int(w[0]>0))+str(int(sum(w)>0))
    print('Update programs and intermediate weights checked.')
def check_selection():
    # Use the independently implemented 16^4 exhaustive reference.
    source=json.loads((R/'source/kosen/stimuli.json').read_text())
    index=audit.index()
    arms={(r['examples']):r for r in read('arms.csv') if r['arm']=='joint_gp22'}
    agg=defaultdict(Fraction);gs=defaultdict(list)
    for r in read('choose_third.csv'):gs[r['first'],r['available']].append(r)
    assert len(gs)==990
    for (first,chars),rows in gs.items():
        def pair(q):return tuple(chars.index(j) for j in q)
        m=(1<<65536)-1
        for q in first.split():m &= index[pair(q)][source['study'][q]]
        vals=[];roles=[]
        for r in rows:
            q=r['third'];sets=first.split()+[q]
            choices=index[pair(q)]
            freq=[(m&mask).bit_count() for mask in choices.values()]
            merits=m.bit_count()**2-sum(k*k for k in freq)
            if int(r['prefix_candidates']):
                assert m.bit_count()==int(r['prefix_candidates']) and merits==int(r['split'])
            else:assert int(r['split'])==0
            vals.append(int(r['split']))
            roles.append(len({q[0] for q in sets}&{q[1] for q in sets}))
            row=arms[' '.join(sorted(sets))]
            assert row['final']==r['final']
            assert (m&choices[source['study'][q]]).bit_count()==int(row['survivors'])
        for key,fs in [('passive',[0]*len(rows)),('active',vals),('wiring',roles)]:
            selected=[r for r,f in zip(rows,fs) if f==max(fs)]
            agg[key]+=Fraction(len(rows)*sum(int(r['final']) for r in selected),len(selected))
    for d in read('selection.csv'):
        assert abs(float(agg[d['strategy']]/(24*6300))-float(d['final_rate']))<1e-12
    print('All 990 prefixes and 6,300 completions checked.')
def check_question():
    q=read('questions.csv')
    for d in audit.audit()[:3]:
        rows=[r for r in q if int(r['budget'])==d['bits']]
        assert sum(int(r['final']) for r in rows)==d['fixed_count']
        assert sum(int(r['first']) for r in rows)==d['first_count']
        assert sum(int(r['final'])==24 for r in rows)==d['fixed_full']
        assert sum(bool(r['next_pair']) for r in rows)==(d['queries_for_next_round'] if d['bits']<2 else 0)
    r=audit.random_audit()
    assert sum(int(v['fixed']) for v in read('random_bit.csv'))==r['fixed_count']
    assert sum(int(v['perfect']) for v in read('random_bit.csv'))==r['fixed_full']
    print('Agreement and query outcomes independently reproduced.')
def rebuild():
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        shutil.copytree(R/'source',tmp/'source')
        for p in [R/'merge.py',R/'select_third.py',R/'order.py',R/'arithmetic/numeric.py']:
            dst=tmp/p.relative_to(R)
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy(p,dst)
            subprocess.run([sys.executable,str(dst)],cwd=tmp,check=True,stdout=subprocess.DEVNULL)
        outs=sorted((R/'results').glob('*'))+sorted((R/'arithmetic').glob('*.csv'))
        for p in outs:
            assert (tmp/p.relative_to(R)).read_text()==p.read_text(),p.name
        print('Reconstructed',len(outs),'files.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--full',action='store_true')
    if ap.parse_args().full:rebuild()
    check_program();check_question();check_selection()
    subprocess.run([sys.executable,'verify_numeric.py'],cwd=R/'arithmetic',check=True)
