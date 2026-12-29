"""Recreate results in a fresh directory and compare. Use --full to rebuild the C++ counts too."""
import argparse,sys,subprocess,shutil,tempfile
from pathlib import Path
BASE=Path(__file__).resolve().parent
def main(full):
    with tempfile.TemporaryDirectory() as work:
        dst=Path(work)/'one'
        shutil.copytree(BASE,dst,ignore=shutil.ignore_patterns('__pycache__','*.pyc'))
        check=sorted(p.relative_to(BASE) for name in ('results','instructions','radix','exact') for p in (BASE/name).glob('*.csv'))
        frozen=['exact/coverage.csv','exact/exact.csv','exact/distribution.csv']
        if not full:check=[i for i in check if i.as_posix() not in frozen]
        for i in check:(dst/i).unlink()
        def run(name,*args):
            f=dst/name
            print('Running',name,flush=True)
            subprocess.run([sys.executable,str(f),*args],cwd=f.parent,check=True,stdout=subprocess.DEVNULL)
        run('worked.py');run('intervention.py');run('validation.py')
        run('verify_worked.py')
        run('instructions/registers.py');run('radix/radix.py')
        if full:
            cxx=shutil.which('g++') or shutil.which('clang++')
            if not cxx:raise SystemExit('C++17 compiler required for --full')
            exe=dst/'check.exe'
            subprocess.run([cxx,'-O3','-std=c++17','exact.cpp','-o',str(exe)],cwd=dst/'exact',check=True)
            subprocess.run([str(exe)],cwd=dst/'exact',check=True)
        run('exact/verify.py')
        for p in check:
            assert (BASE/p).read_text(encoding='utf-8')==(dst/p).read_text(encoding='utf-8'),p
        print('All',len(check),'regenerated CSV files agree.')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--full',action='store_true')
    main(ap.parse_args().full)
