"""Run all the certificates and compare the complete stdout with the saved files."""
from pathlib import Path
import subprocess,sys,tempfile,os
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise RuntimeError("Run without -O")
def check(cmd,stem):
    result=subprocess.check_output(cmd,text=True)
    if result!=Path(stem+'.txt').read_text():
        raise RuntimeError(stem+" output mismatch")
    print(stem,"OK",flush=True)
for s in ['local','recurrence','tail_proof','return11','bounce_only','wave','eight','gate','periodic_pair','reverse','center_bounds','helix','normal_form']:
    check([sys.executable,'-B',s+'.py'],s)
with tempfile.TemporaryDirectory() as d:
    for stem in ('seed','rays','cells'):
        binary=str(Path(d)/(stem+'.exe'))
        subprocess.run([os.environ.get("CXX","g++"),'-std=c++17','-O3',stem+'.cpp','-o',binary],check=True)
        check([binary],stem)
