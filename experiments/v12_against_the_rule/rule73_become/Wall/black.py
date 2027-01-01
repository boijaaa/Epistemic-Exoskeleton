"""Use the odd-time clock trace to check the next even central black interval."""
import sys,struct
from pathlib import Path
from hashlib import sha256
data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()==(Path(__file__).parent.parent/'Observer'/'binary.sha256').read_text().split()[0]
for h in (2,4,8,16,32,64):
    first=None
    best=0
    for t in range(h,len(data)//8+1,h):
        low=struct.unpack_from('<Q',data,16*(t//2-1))[0]
        k=(low^(low+1)).bit_length()-1
        assert 0<k<64
        length=4*k-3
        if length>=2*h+1 and first is None:first=(t,length)
        best=max(best,length)
    print('h',h,'need',2*h+1,'first (time, length)',first,'maximum',best)
