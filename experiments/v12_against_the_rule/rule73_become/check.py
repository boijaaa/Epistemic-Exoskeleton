"""Run from anywhere. Generated data stay in a disposable copy."""
import sys,subprocess,shutil,tempfile,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
def integrity(folder):
    for line in (folder/'MANIFEST.sha256').read_text().splitlines():
        sha,name=line.split('  ',1)
        assert hashlib.sha256((folder/name).read_bytes()).hexdigest()==sha,name
def run(here,args,log=None,err=None):
    proc=subprocess.run(args,cwd=here,capture_output=True,check=True)
    if log:assert proc.stdout==(here/log).read_bytes(),log
    if err:assert proc.stderr==(here/err).read_bytes(),err
    print(here.name,args[-1],'OK',flush=True)
def py(d,name,log=True):
    run(d,[sys.executable,'-B',name+'.py'],name+'.log' if log else None)
def build(d,f):
    run(d,['g++','-O3','-std=c++17',f+'.cpp','-o',f])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    integrity(base)
    integrity(base/'Observer')
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)/'work'
        shutil.copytree(base,root,ignore=shutil.ignore_patterns('*.bin','__pycache__'))
        b=root/'Become'
        o=root/'Observations'
        w=root/'Wall'
        for name in ['edgecode','five','nodate','certify','handoff','independent']:py(b,name)
        for name in ['example','learn','refine']:py(o,name)
        for name in ['correspondence','edges','spacing','linear','selfscale','seed_local','seed_finite','annihilator','observer','marker']:py(root/'Observer',name,False)
        if '--replay' in sys.argv:
            for d,n in [(b,'become'),(b,'compile16'),(w,'planted')]:
                build(d,n)
                run(d,['./'+n],n+'.log')
            build(o,'rows')
            run(o,['./rows','1048576'],'rows.txt','past.txt')
        integrity(root)
    print('Passed. Large binary traces are checked separately.')
