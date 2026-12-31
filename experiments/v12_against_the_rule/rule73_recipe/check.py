"""Check the five original archives, the shared example and the two directions."""
import argparse
import csv
import os
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

BASE = Path(__file__).resolve().parent
NAMES = ('Reach', 'Shanti', 'Relay', 'Navras', 'Recipe')

def require(ok, message):
    if not ok:
        raise SystemExit('Mismatch in ' + str(message))

def read(name):
    return (BASE / name).read_text(encoding='utf-8')

def archives():
    for name in NAMES:
        folder = 'Rule73-' + name
        with ZipFile(BASE / (folder + '.zip')) as z:
            members = [i.filename for i in z.infolist() if not i.is_dir()]
            require(len(members) == len(set(members)), folder)
            for f in members:
                require(f.startswith(folder + '/') and '..' not in Path(f).parts, f)
                require(z.read(f) == (BASE / f).read_bytes(), f)
            print(folder, len(members), 'files OK', flush=True)
    prior = BASE / 'Rule73-Navras/prior'
    for p in (BASE / 'Rule73-Relay').rglob('*'):
        if p.is_file() and '__pycache__' not in p.parts and not p.name.startswith('.'):
            require(p.read_bytes() == (prior / p.relative_to(BASE / 'Rule73-Relay')).read_bytes(), p)

def records():
    w = '000220220000'
    t = 15757805
    require('new 0 15757808 15757877 69 22 ' in read('Rule73-Reach/long.txt'), 'gap')
    require('changed=8 of 22' in read('Rule73-Shanti/trace.txt'), 'alignment')
    require(f'record T {t} {w*2}0220 clock26 2' in read('Rule73-Relay/examples.txt'), 'two blocks')
    audit = read('Rule73-Navras/audit.txt')
    require(f'ready T={t} prior=1101102 now=220220000 m=25 g=69' in audit, 'receiver')
    require('k=1 Wk=1959 sync=275 pair=2 nextW=1' in audit, 'counts')
    triples = [(int(a), int(b)) for a,b,m,h in map(str.split, read('Rule73-Navras/space.txt').splitlines()) if int(m)>=36]
    require(triples == [(4746824,64730), (9709787,1449217)], 'triple blocks')
    table = {}
    for row in csv.DictReader(read('Rule73-Recipe/first.csv').splitlines()):
        d = row['direction']
        n = int(row['n'])
        start, end = int(row['first_start']), int(row['first_finish'])
        b = int(row['wall_width'])
        c = {'out':5, 'in':3}[d]
        require(end == start + 3*n and end <= 80000000, (d,n))
        require(b>=n+1 and start<=int(row['wall_limit'])==11*b//2-2-c*n, (d,n,b))
        require(b==n+1 or 11*(b-1)//2-2-c*n < start, (d,n,b-1))
        table[d,n] = (start,end)
    require(set(table)=={(d,n) for d,m in [('in',22),('out',15)] for n in range(1,m+1)}, 'range')
    require(table['in',22]==(t+8,t+74) and table['out',15]==(16287327,16287372), 'first times')
    turns = read('Rule73-Recipe/turn.txt')
    for example in ['135027 out 8 in52 -1', '6963 out 9 in52 5 out54 0',
                    '1720723 out 10 in52 5 out54 1', '48610369 out 11 in52 5 out54 4']:
        require('lower witness '+example in turns, example)
    print('Shared example, 37 first times and four counterexamples OK', flush=True)

def replay(full, trace):
    env = os.environ.copy()
    for key in ('TRACE','LONG','FULL','PYTHONOPTIMIZE'):
        env.pop(key, None)
    env.setdefault('OMP_NUM_THREADS', '6')
    with tempfile.TemporaryDirectory() as work:
        if full:
            if not trace:
                app = Path(work) / 'run'
                trace = Path(work) / 'rings.bin'
                subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp',
                                BASE/'Rule73-Recipe/run.cpp','-o',app], check=True)
                subprocess.run([app, '80000000', trace], env=env, check=True)
            env.update(TRACE=str(trace.resolve(strict=True)), FULL='1')
        # Navras calls its bundled Relay. The two copies have been compared above.
        for name in ('Reach','Shanti','Navras','Recipe'):
            print('Running',name,flush=True)
            subprocess.run(['bash','check.sh'],cwd=BASE/('Rule73-'+name),env=env,check=True)

if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--replay', action='store_true', help='run the standard checks')
    mode.add_argument('--full', action='store_true', help='also run the long computations')
    ap.add_argument('--trace',type=Path,help='reuse the 80 million step binary for --full')
    opt = ap.parse_args()
    if opt.trace and not opt.full:
        ap.error('use --trace with --full')
    archives()
    records()
    if opt.replay or opt.full:
        replay(opt.full, opt.trace)
    print('All selected checks passed.')
