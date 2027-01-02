"""Fast checks for the distribution, without rebuilding Lean or the large C++ searches."""
import re
import subprocess as sp
import sys
from pathlib import Path

if not __debug__:raise SystemExit('Enable assertions')
base=Path(__file__).resolve().parent
def repeat(directory,script,expected):
    work=base/directory
    output=sp.check_output([sys.executable,'-B',script],cwd=work)
    assert output.decode().splitlines()==(work/expected).read_text().splitlines(), script
    print('PASS',directory,script)
log=(base/'lean-check.log').read_text()
checked=re.findall(r'^Checking (\w+\.lean)$',log,re.M)
assert sorted(checked)==sorted(p.name for p in (base/'lean').glob('*.lean'))
assert [s+'.lean' for s in (base/'lean/check.sh').read_text().split('for name in ')[1].split(';')[0].split()]==checked
assert 'Lean (version 4.13.0' in log and '(18, 447, 6)' in log
assert all(word not in log for word in ['warning:', 'error:', 'sorryAx','native_decide'])
deps={k:set(s.split(', ')) for k,s in re.findall("'([^']+)' depends on axioms: \\[([^\\]]*)\\]",log)}
assert all(d<={'propext','Classical.choice','Quot.sound'} for d in deps.values())
for name in ['Boundary.strict_diagonal','Boundary.general','Boundary.combined','Boundary.at12',
             'Transfer.exact_correct','AllBases.all_multipliers','Check.endpoints','Check.criterion',
             'Reduction.if_covered','Reduction.fails_cover','Compact.exact','Compact.times_iff',
             'Pairing.iff184','Pairing.iff185','Pairing.local_cap','EvenTen.exact',
             'Cut.assign','Cut.realize']:
    assert name in deps,name
print('PASS transcript for',len(checked),'Lean files')
repeat('.','bounds.py','diagonal.csv')
repeat('transfer','compact.py','compact.log')
repeat('transfer','direct.py','direct.log')
repeat('twelve','balance.py','balance.log')
repeat('twelve','odd.py','odd.log')
repeat('twelve','summary.py','summary.log')
repeat('twelve/local','combined.py','combined.log')
