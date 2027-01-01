"""y from previous Dwell-Relay file, packed in chronological order, lsb first."""
from zipfile import ZipFile
import sys
if len(sys.argv)>1:
    from numpy import frombuffer,packbits
    with ZipFile(sys.argv[1]) as f:
        y=frombuffer(f.read('Rule73-Dwell-Relay/words.bin'),'u1')&1
    assert len(y)==9200000
    open('y.bits','wb').write(packbits(y,bitorder='little').tobytes())
