from pathlib import Path
import re
for f in 'Inter Sign Integral Scout Shell Volume Close Two Limit Measure'.split():
    t=Path('math',f+'.lean').read_text()
    ns=re.search(r'^namespace (\S+)',t,re.M)[1]
    for n in re.findall(r'^(?:theorem|lemma) (\S+)',t,re.M):
        print('#print axioms',ns+'.'+n)
