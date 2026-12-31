"""Regenerate the tables and compare them to the included files. Run from this directory."""
import subprocess as sp
from tempfile import TemporaryDirectory
from pathlib import Path
from sys import executable
import shutil
here = Path(__file__).resolve().parent
with TemporaryDirectory() as d:
    tmp = Path(d)
    for f in ['enum.cpp','frontier.cpp','wide.h','phases.py']:
        shutil.copyfile(here/f, tmp/f)
    for name in ['enum','frontier']:
        sp.run(['g++','-O3','-std=c++17',name+'.cpp','-o',name],cwd=d,check=True)
    with (tmp/'enum.txt').open('wb') as out:
        sp.run([str(tmp/'enum')],stdout=out,cwd=d,check=True)
    sp.run([executable,'phases.py'],cwd=d,check=True)
    with (tmp/'enum.txt').open('rb') as src,(tmp/'verdict.txt').open('wb') as out:
        sp.run([str(tmp/'frontier'),'66'],stdin=src,stdout=out,cwd=d,check=True)
    for f in ['enum.txt','phases.csv','verdict.txt']:
        assert (tmp/f).read_bytes()==(here/f).read_bytes(),f
print('OK')
