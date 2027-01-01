"""Rebuild the finite certificates. Use --full for both long seed replays."""
import argparse,os,subprocess,sys,tempfile,shutil,hashlib
from pathlib import Path
if not __debug__:raise RuntimeError("Use Python without -O")
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--full',action='store_true')
p.add_argument('--prior',action='store_true')
p.add_argument('--reuse',type=Path,help='Directory with existing long.bin and center.bin')
args=p.parse_args()
os.environ.setdefault('OMP_NUM_THREADS','6')
def run(w,cmd,saved=None,data=None):
    r=subprocess.run(cmd,cwd=w,check=True,stdout=subprocess.PIPE,input=data)
    if saved and r.stdout.decode().splitlines()!=(w/saved).read_text().splitlines():
        raise ValueError('output mismatch: '+saved)
    print(w.name, saved or cmd[0], 'OK',flush=True)
def py(w,s,out=None,*a):run(w,[sys.executable,'-B',s+'.py',*a],out or s+'.txt')
def build(w,s):
    b=w/s
    subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native','-fopenmp',str(w/(s+'.cpp')),'-o',str(b)],check=True)
    return str(b)
def sha(file):
    h=hashlib.sha256()
    with file.open('rb') as f:
        for chunk in iter(lambda:f.read(2**20),b''):h.update(chunk)
    return h.hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    base=Path(tmp)/'work'
    shutil.copytree(root,base,ignore=shutil.ignore_patterns('__pycache__','*.bin','.git'))
    h,s,f,c,w=[base/x for x in ('history','seed','front','center','wall')]
    for name in ('inverse','diagonal'):py(h,name)
    py(base/'prior','local')
    py(f,'generate36','front36.txt')
    py(f,'front36','front36_output.txt')
    py(f,'template')
    assert (f/'template.json').read_text()==(root/'front/template.json').read_text()
    py(f,'first36','first36_output.txt')
    py(c,'interior')
    assert (c/'interior.csv').read_text()==(root/'center/interior.csv').read_text()
    py(w,'lookahead')
    assert (w/'outer.in').read_text().split()[-1]==__import__('json').loads((f/'template.json').read_text())['V']
    run(w,[build(w,'bridge'),'40'],'bridge.txt',(w/'outer.in').read_bytes())
    if args.prior:subprocess.run([sys.executable,'-B',str(base/'prior/check.py')],check=True)
    if args.full or args.reuse:
        dest=args.reuse.resolve() if args.reuse else base
        a,b=dest/'center.bin',dest/'long.bin'
        if not args.reuse:
            run(h,[build(h,'history'),'15758000',str(a)],'history.txt')
            run(s,[build(s,'seed'),'14000000',str(b)])
        assert sha(a)=='d2a931facb46145b3429cad950b894e29ad1487483a94ddd64c861514b6e86bf'
        assert sha(b)=='b06e4fca8571da233f9d8afd5113ab55e6332fa16e1c6477877525fb556effad'
        py(h,'gate21','gate21.txt',str(a))
        run(h,[build(h,'forecast'),str(a)],'forecast.txt')
        run(s,[build(s,'ap3'),str(b),'14000000'],'ap3final.txt')
        if args.full:
            run(h,[build(h,'direct'),str(a)],'direct.txt')
            run(s,[build(s,'verify_colors'),str(b)],'verify_colors.txt')
print('OK')
