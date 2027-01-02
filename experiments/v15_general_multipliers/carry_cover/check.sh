#!/usr/bin/env bash
# Light audit of packaged data. Long enumeration and Lean are separate.
set -euo pipefail
cd "$(dirname "$0")"
python3 -B cover/witness.py |cmp - cover/witness.log
python3 -B closure/verify.py |cmp - closure/summary.log
python3 -B recount/check.py |cmp - recount/summary.log
python3 -B recount/cuts.py |cmp - recount/cuts.log
(cd transversal; python3 -B verify.py |cmp - verify.log; python3 -B eight.py |cmp - eight.log; python3 -B prior_sieve/verify.py)
python3 -B judge.py |cmp - witness185.json
python3 -B - <<'PY'
from pathlib import Path
import re
L=Path('lean-check.log').read_text()
assert len(re.findall(r'^Checking ',L,re.M))==50 and not re.search(r'sorryAx|error:',L)
deps=re.findall(r'depends on axioms: \[(.*?)\]',L)
assert len(deps)==101
assert all(set(line.split(', '))<=set(['propext','Classical.choice','Quot.sound']) for line in deps)
assert Path('closure/baseline.txt').read_text().endswith(Path('matching/new.txt').read_text())
assert 'done step 380 new 0 raw 2417929 pass 316846 six 25550733 edges 214286 tri 808 ok 380 time' in Path('matching/f0.log').read_text()
print('PASS. Recorded certificates, orbit indices, 185-digit example, Lean log.')
PY
