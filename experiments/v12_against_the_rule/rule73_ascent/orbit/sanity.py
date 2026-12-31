"""Small independent full-row, single-seed checks of the clock export."""
import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from array import array
import os
os.environ['OMP_NUM_THREADS']='2'
with TemporaryDirectory() as tmp:
    for N in [511,512,513,4095,10487]:
        path=Path(tmp)/'series.bin'
        subprocess.run(['./run',str(N),str(path)],check=True,stderr=subprocess.DEVNULL)
        T=array('Q',path.read_bytes())
        assert len(T)==N+2
        width=N+140
        row=1<<width
        mask=(1<<(2*width+1))-1
        for t,a in enumerate(T):
            b=row>>width
            assert a==sum((1-((b>>(2*i))&1))<<i for i in range(64))
            l,r=row<<1,row>>1
            row=(~(l|r|row)|(row&(l^r)))&mask
        print(N,'all 64 clocks OK')
