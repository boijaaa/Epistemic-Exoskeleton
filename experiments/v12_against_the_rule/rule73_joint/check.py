"""Check the saved reports and counts only. See subdirectories to rerun experiments."""
from pathlib import Path
import csv
base=Path(__file__).resolve().parent
def rows(p):
    with (base/p).open() as f:return list(csv.DictReader(f))
def table(p):
    return [list(map(int,row.split())) for row in (base/p).read_text().splitlines()]
cnt=rows('center/counts.csv')
assert [sum(int(s[k]) for s in cnt) for k in ('classes','impossible','wall','ambiguous','slow')]==[836660,831139,30,5482,9]
assert 'best 0 4528870 27' in (base/'streaks/results.txt').read_text()
assert 'best 1 907275 17' in (base/'streaks/results.txt').read_text()
assert len(rows('materials/phases.csv'))==30202
v=table('materials/verdict.txt')
assert [x[0] for x in v]==list(range(1,127))
u={x[0] for x in v if x[-1]<=0}
assert len(u)==46
matches=rows('materials/conspiracy.csv')
assert len(matches)==126
assert all(int(x['joint_open'])==int(x['conspiracy_open'])==(int(x['id']) in u) for x in matches)
for i,num in [(9,{23,34}),(10,{3})]:
    a=rows(f'seed/inverse{i}.csv')
    assert set(map(int,a[-1]['possible_ids'].split()))&u==num
d=[r for r in rows('seed/seed.csv') if int(r['id']) in u]
assert d==rows('seed/candidates.csv')
for f,S in [('two',{3,23,25,26,34,41,45,113}),('three',{3}),('two_gap0',{3,23})]:
    assert {int(r['id']) for r in d if int(r[f])>0}==S
assert max(int(r['max_run']) for r in d)==5
q=table('bridge/verified31.txt')
assert [x[0] for x in q]==list(range(1,127)) and min(x[-1] for x in q)==0
assert len(rows('bridge/small.csv'))==126
a=rows('both/two_rows.csv')
assert len(a)==28 and sum(x['rule']=='73' for x in a)==20
assert all(int(x['match'])==(x['rule']!='73') for x in a)
p=rows('both/pairs.csv')
assert list(map(int,p[2].values()))==[20,291548,4018537,15,0]
assert list(map(int,p[3].values()))==[24,21547,479229,0,0]
assert sum(999969-i for i in range(144,999969,8))==62478626827
print('all stored counts consistent')
