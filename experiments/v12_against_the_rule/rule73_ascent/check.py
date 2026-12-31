"""Quick tests, excluding the large orbit runs. No third-party packages required."""
from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parent
for d,f,o in [('exact','theorem','theorem'),('exact','lattice','lattice'),
              ('lift','classify','classification'),('lift','seeds',None),
              ('past','antecedent','antecedent'),('past','verify','verify'),
              ('wall','check','verified')]:
    content=subprocess.check_output([sys.executable,f+'.py'],cwd=root/d,text=True)
    if o:assert content==(root/d/(o+'.txt')).read_text()
    print(d+'/'+f+'.py','OK')
data=(root/'orbit/orbit.txt').read_text().splitlines()
assert sum(int(a.split()[5]) for a in data if a.startswith('exact '))==270453
assert 'max k 32 s 15757807 t 15757812 last 15757876 next 15757879' in data
x=(root/'orbit/witness.txt').read_text().split()
assert x==['7694386','3341500','100000000000'*6+'1']
assert (root/'orbit/scan.txt').read_text().splitlines()[-1]=='6 9 7694386 3341500'
print('orbit files: summary checks OK. To rerun the full orbit, see orbit/README.md.')
