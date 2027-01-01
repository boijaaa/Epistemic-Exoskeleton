"""Check the eight archives offline. --replay also executes the saved experiments in temporary copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from collections import Counter
from hashlib import sha256
import argparse, csv, json, os, shutil, subprocess, sys

ROOT = Path(__file__).resolve().parent

def check(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def table(p, sep=','):
    with p.open(encoding='utf-8-sig', newline='') as f:
        return list(csv.DictReader(f, delimiter=sep))

def check_manifest(folder, manifest):
    names = set()
    for line in (folder/manifest).read_text(encoding='utf-8').splitlines():
        h, name = line.split('  ',1)
        check(not Path(name).is_absolute() and '..' not in Path(name).parts, name)
        check(name not in names and digest(folder/name) == h, name)
        names.add(name)
    paths = {p.relative_to(folder).as_posix() for p in folder.rglob('*')
             if p.is_file() and '__pycache__' not in p.parts and p.suffix not in ('.olean','.ilean')}
    check(names | {manifest} == paths, f'{manifest}: unlisted/missing files {paths ^ (names | {manifest})}')

def unpack(tmp):
    folders = [None]
    for i, zpath in enumerate(sorted((ROOT/'archives').glob('*.zip')),1):
        check(zpath.stem.startswith(f'{i:02}-'), zpath.name)
        with ZipFile(zpath) as z:
            check(len(z.namelist()) == len(set(z.namelist())), zpath.name)
            for f in z.namelist():
                check(f.startswith(zpath.stem + '/') and '..' not in f.split('/') and '\\' not in f, f)
            z.extractall(tmp)
        d = tmp/zpath.stem
        check_manifest(d, 'SHA256SUMS')
        check((d/'README.md').read_bytes()==(ROOT/'stages'/(d.name+'.md')).read_bytes(), d.name)
        folders.append(d)
    check(len(folders)==9, 'expected 8 archives')
    return folders

def saved(d):
    files = {'02-blind.txt':(2,'log.txt'), '03-self-repair.csv':(3,'checks.csv'),
             '05-rule73.csv':(5,'selections.csv'), '07-A-trace.csv':(7,'A-trace.csv'),
             '07-F-trace.csv':(7,'F-trace.csv')}
    for i in (1,4,6,7,8):
        files[d[i].name+'.csv'] = i,'results.csv'
    for f in (ROOT/'data').iterdir():
        i, name = files.get(f.name,(8,f.name))
        check(f.read_bytes()==(d[i]/name).read_bytes(),f.name)
    for path, source in [('PROTOCOL.md','protocol.md'), ('METHODS.md','methods.md'),
                         ('IUT-Recursion10.html','IUT-Recursion10.html')]:
        check(digest(ROOT/path)==digest(d[8]/source),path)
    for p in (ROOT/'examples').glob('*/*'):
        if p.suffix not in ('.txt','.lean'): continue
        orig = d[8]/('audit' if p.stem=='ReplayO' else 'cases/'+p.parent.name)/p.name
        check(digest(p)==digest(orig),p.name)
    a = table(d[1]/'results.csv')
    check(len(a)==72 and [sum(int(t['first_success'])>0 for t in a
          if t['condition']==c and t['deleted']!='clean') for c in 'ABCDEF']==[0,4,5,7,9,10],'01')
    check('noCommonRule' in (d[2]/'log.txt').read_text(),'02')
    for i,n in [(3,6),(4,24)]:
        v = table(d[i]/'checks.csv')
        check(sum(r['file'].endswith('/Main.lean') and r['lean_exit']=='0' for r in v)==n, str(i))
        for r in v: check(digest(d[i]/r['file'])==r['sha256'], r['file'])
    a = table(d[4]/'results.csv')
    check(len(a)==24 and sum(int(r['共通式の判定'])>0 for r in a)==10 and
          sum(r['資料の転用（記録）']=='設計に反映' for r in a)==9, '04')
    notes = table(d[5]/'selections.csv')
    check(Counter(r['帰属根拠'] for r in notes)=={'指示':9,'記録':12},'05')
    check(digest(d[5]/'selections.csv')==digest(d[6]/'selections.csv'),'05 → 06')
    check(digest(d[4]/'results.csv')==digest(d[6]/'prior_results.csv'),'04 → 06')
    for name in ['G4.txt','G5.txt','shuffle.csv']:
        check(digest(d[6]/name)==digest(d[8]/name),name)
    a = table(d[6]/'results.csv')
    check(len(a)==12 and sum(r['操作の利用']=='適用' for r in a)==3 and
          sum(int(r['最終共通式'])>0 for r in a)==3, '06')
    for p in d[6].rglob('*.lean'):
        check(digest(p)==digest(d[7]/'prev'/p.relative_to(d[6])),p.name)
    a = table(d[7]/'checks.csv')
    check(len(a)==57 and sum(r['stage']!='Base' for r in a)==42 and
          all(r['exit']=='0' and r['flag']=='0' for r in a),'07')
    check_ten(d[8])
    print('OK: archives 01–08, links between stages, participant and evaluator code, stored counts')

def check_ten(z):
    checks=table(z/'checks.csv')
    attempts=table(z/'attempts.csv')
    results=table(z/'results.csv')
    check(len(results)==24 and len(checks)==240 and len(attempts)==330,'08 totals')
    keys={(r['alias'],int(r['round'])) for r in checks}
    check(keys=={(r['記号'],i) for r in results for i in range(1,11)}, '08 keys')
    for r in checks:
        p=z/'cases'/r['alias']/('R%02d.lean'%int(r['round']))
        check(digest(p)==r['sha256'] and (r['exit'],r['flag'],r['frozen'])==('0','0','1'),str(p))
    for r in attempts:
        p=z/'cases'/r['alias']/'attempts'/('R%02d'%int(r['round']))/r['attempt']
        check(digest(p.with_suffix('.lean'))==r['sha256'],str(p))
        check(str(json.loads(p.with_suffix('.json').read_text())['exit'])==
              r['original_exit']==r['rerun_exit'],str(p))
    check(sum(r['original_exit']!='0' for r in attempts)==86, '08 failed attempts')
    grades=table(z/'grades.psv','|')
    review=table(z/'review.psv','|')
    check(len(grades)==len(review)==24 and
          {(r['alias'],r['code'],r['syntax']) for r in grades}==
          {(r['alias'],r['C'],r['S']) for r in review},'08 review')
    for arm,mode,c,s,n in [('R','再帰',4,2,62),('T','通常改稿',5,3,21)]:
        group=[r for r in results if r['方式']==mode]
        cites={(r['alias'],r['round']) for r in table(z/'references.csv') if r['arm']==arm}
        check(len(group)==12 and len(cites)==n and all(r['完遂']=='0' for r in group)
              and sum(int(r['R10'])>=1 for r in group)==c
              and sum(r['R10']=='2' for r in group)==s, mode)
        print(f'08 {mode}: complete 0/12, codes {c}/12, syntax {s}/12, explicit references {n}/120')

def replay(d):
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    lean=shutil.which(env.get('LEAN','lean'))
    check(lean is not None,'Lean 4.8.0 required. Set LEAN or PATH.')
    lean=str(Path(lean).absolute())
    env.update(LEAN=lean, PATH=str(Path(lean).parent)+os.pathsep+env['PATH'])
    version=subprocess.check_output([lean,'--version'],text=True)
    check('version 4.8.0,' in version,version)
    def run(i,*a):
        print('Replaying',d[i].name,*a,flush=True)
        subprocess.run([('bash' if a[0].endswith('.sh') else sys.executable),*a],
                       env=env,cwd=d[i],check=True)
    def compare(i, filename, check_cols=None):
        new=table(d[i]/filename)
        with ZipFile(ROOT/'archives'/(d[i].name+'.zip')) as z:
            import io
            old=list(csv.DictReader(io.StringIO(z.read(d[i].name+'/'+filename).decode('utf-8-sig'))))
        if check_cols:
            select=lambda rows:[[r[k] for k in check_cols] for r in rows]
            new,old=select(new),select(old)
        check(new==old,d[i].name+'/'+filename)
    run(1,'run.py')
    compare(1,'results.csv')
    run(2,'verify.sh')
    run(3,'verify.py')
    # The historical B first draft hit a 12 s timeout. Check the finals only.
    finals=[r for r in table(d[3]/'checks.csv') if r['file'].endswith('/Main.lean')]
    check(len(finals)==6 and all(r['lean_exit']=='0' for r in finals),'03 finals')
    for i in (4,6,7):
        run(i,'verify.py')
        compare(i,'checks.csv')
        run(i,'summary.py')
        compare(i,'results.csv')
    run(5,'verify_pulse.py')
    run(5,'verify_more.py')
    for f in ['pulse.csv','neti.csv']: compare(5,f)
    run(8,'verify.py','--all-attempts','--deps')
    run(8,'audit/collect.py')
    run(8,'audit/run.py')
    run(8,'notes.py')
    run(8,'summary.py')
    for f in ['checks.csv','attempts.csv','references.csv','results.csv','dependencies.csv']:
        compare(8,f)
    check_ten(d[8])
    print('OK: replayed recorded checks on temporary copies. No AI answers regenerated.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true',help='requires Lean 4.8.0 and bash')
    args=parser.parse_args()
    if not __debug__: raise SystemExit('Please run without -O')
    check_manifest(ROOT,'SHA256SUMS')
    with TemporaryDirectory() as tmp:
        d=unpack(Path(tmp))
        saved(d)
        if args.replay: replay(d)
