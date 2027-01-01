import tempfile,sys,subprocess,shutil,json
from pathlib import Path
def first():
    table={int(a):int(b) for a,b in map(str.split,open('table8.txt'))}
    row=[table[1<<i] for i in range(16,-1,-1)]
    return ''.join(str(row[j]) for j in (0,3,4,5,-3,-7,-8,-10))
def oracle(t):
    x=1
    for i in range(t):
        v=x<<2
        if i&1:v|=3|(3<<(2*i+3))
        x=(~(v|(v>>1)|(v>>2))|((v>>1)&(v^(v>>2))))&((1<<(2*i+3))-1)
    return [t%2,hex(x)]
def run():
    c=first()
    seq=[8,16,32,64,128,65,73,127,1024,4096,8192]
    for h,k in zip(seq,seq[1:]):
        with tempfile.TemporaryDirectory() as wd:
            shutil.copy('worker.py',wd)
            output=subprocess.check_output([sys.executable,'-I','worker.py',str(h),c,str(k)],cwd=wd)
        r,nxt,three=json.loads(output)
        assert r==73
        assert three==[oracle(h*i) for i in (1,2,3)]
        print('h',h,'code',c,'unique',r,'full rows',h,2*h,3*h,'and backgrounds OK')
        c=nxt
if __name__=='__main__':run()
