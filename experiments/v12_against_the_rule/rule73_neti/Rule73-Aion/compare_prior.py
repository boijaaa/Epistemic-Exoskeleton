"""Optional check against the earlier Rule73-Dwell-Relay.zip."""
import numpy as np,sys
from zipfile import ZipFile
w=np.memmap('wall512.bin','<u8','r').reshape(-1,8)
with ZipFile(sys.argv[1]) as f:
    p='Rule73-Dwell-Relay/'
    b=np.frombuffer(f.read(p+'words.bin'),'u1')[:len(w)]
    assert np.array_equal(b,w[:,0]&127)
    cuts=[s.split() for s in f.read(p+'cuts.txt').decode().splitlines()]
    assert all(w[int(k),0]==int(x,16) for k,x in cuts)
    print('W7 agrees on',len(b),'samples. W64 agrees at',len(cuts),'saved cuts.')
