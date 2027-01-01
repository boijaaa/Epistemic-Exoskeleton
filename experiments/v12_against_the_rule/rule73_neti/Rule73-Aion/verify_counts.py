"""Check the classifications and all survivors from aligned.cpp."""
from pathlib import Path
lines=Path("aligned.log").read_text().splitlines()
assert lines[0]=='W108 distinct 5501750'
records=[list(map(int,s.split()[1:])) for s in lines if s.startswith('survivor')]
blocks=[s.split() for s in lines if s.startswith('block')]
assert [int(s[1])for s in blocks]==list(range(1,9))
assert sum(int(s[-1].split('=')[1]) for s in blocks)==len(records)==29
assert all((q,p,d)==(5,1,13) for b,q,p,d in records)
print(len(records),'survivors, all constant with q=5. A fixed constant block requires 7q even.')
if Path('wall512.bin').exists():
    with open('wall512.bin','rb')as f:
        for b,q,p,d in records:
            f.seek(64*b);bit=f.read(1)[0]&1
            for s in range(19,28):
                f.seek(64*(b-(27-s)*q));x=int.from_bytes(f.read(64),'little')
                mask=(1<<min(s-13,13))-1
                assert (x & mask)==bit*mask
    print('Rechecked all 29 retained progressions in the raw file.')
