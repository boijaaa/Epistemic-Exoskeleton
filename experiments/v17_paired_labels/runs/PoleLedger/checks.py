from pathlib import Path
import re, sys
for f in sys.argv[1:]:
    t=Path('math',f+'.lean').read_text()
    ns,=set(re.findall(r'^namespace (\S+)',t,re.M))
    for n in re.findall(r'^(?:theorem|lemma) (\S+)',t,re.M):
        print('#print axioms',ns+'.'+n)
