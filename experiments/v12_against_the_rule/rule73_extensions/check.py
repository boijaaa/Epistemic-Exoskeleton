"""Run from anywhere with Python >= 3.10 and g++ (C++17)."""
from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import sys

root=Path(__file__).resolve().parent
times10=root.parents[1]/'v15_general_multipliers'/'times_10'
def verify(directory, script, saved, *args):
    here=root/directory
    output=run([sys.executable,'-B',script,*args],cwd=here,text=True,stdout=PIPE,check=True).stdout
    assert output==(here/saved).read_text(encoding='utf-8'),script
    print(directory,script,*args,'OK',flush=True)

def compile_and_run():
    with TemporaryDirectory() as td:
        compiler=['g++','-std=c++17','-O3']
        exe=Path(td)/'check'
        run([*compiler,str(root/'walls/edge.cpp'),'-o',str(exe)],check=True)
        out=run([str(exe),'44','86'],text=True,check=True,stdout=PIPE).stdout
        assert [x.rsplit(',',1)[0] for x in out.splitlines()]==(root/'walls/44.csv').read_text().splitlines()
        print('width 86, 44 wall moves OK',flush=True)
        run([*compiler,str(times10/'core12.cpp'),'-o',str(exe)],check=True)
        pairs=[(['7'],'quick.txt'),(['split'],'split.txt')]
        if '--full' in sys.argv:pairs.append(([],'full.txt'))
        for args,fn in pairs:
            out=run([str(exe),*args],text=True,check=True,stdout=PIPE).stdout
            assert out==(times10/fn).read_text(),fn
            print('base 12',fn,'OK',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    verify('rings','short.py','short.txt')
    verify('rings','long.py','long.txt')
    verify('center','center_period.py','center_period.txt')
    verify('center','flux.py','flux.csv')
    verify('center/advance','verify.py','results.csv')
    opts=[f for f in ('--full','--certify') if f in sys.argv]
    verify('center/extend','deep.py','final.txt',*opts)
    verify(times10,'verify.py','verified.txt')
    compile_and_run()
    print('Checks passed. These tests do not validate the written proofs.')
