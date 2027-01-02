"""Recompute the two sets of row orbits, check coverage and read full ranges."""
from pathlib import Path
import subprocess,sys

def check(letter,log,idx):
 s=Path(log).read_text().splitlines()
 assert s[0].startswith('built 80500 B '+('12000' if letter=='A' else '5400')+' one 17400 two 59940 leads 77 group 240 ')
 assert s[1].startswith('e ')
 if s[-1].startswith('DONE'):
  assert s.pop().split()[3:-1]==s[-1].split()[2:-1]
 table=[list(map(int,t.split()[1:-1])) for t in s[2:]]
 assert all(t.startswith('step ') for t in s[2:]) and len(table)>0
 assert all(len(row)==13 and row[idx+1]==0 for row in table)
 assert all(all(x<=y for x,y in zip(a,b)) for a,b in zip(table,table[1:]))
 ids=[t[0] for t in table]
 keys=[int(k.split()[1]) for k in reference.splitlines() if k.startswith(letter)]
 assert ids==keys[:len(ids)]
 # The common PM edge in T is 01. Its endpoint is a singleton iff
 # '0' or '1' occurs as a whole block.
 endpoint=[int(k.split()[1]) for k in reference.splitlines() if k.startswith(letter)
           and {'0','1'}.intersection(k.split()[3:])]
 assert endpoint==keys[:len(endpoint)] and ids[:len(endpoint)]==endpoint
 assert len(endpoint)==(16 if letter=='A' else 5)
 print(letter,'all',len(endpoint),'endpoint orbits covered')
 print(letter,len(ids),'of',len(keys),'orbits checked, last starting index',ids[-1],', six-row tests',table[-1][idx],', rigid',table[-1][idx+1])
if __name__=='__main__':
 if not __debug__:raise SystemExit('Enable assertions')
 reference=subprocess.check_output([sys.executable,'-B','orbit.py']).decode()
 assert reference==Path('orbits.txt').read_text()
 check('A','sg0.log',9)
 check('B','db0.log',10)
 assert len(Path('sg0.log').read_text().splitlines())==56
 assert len(Path('db0.log').read_text().splitlines())==26
 def collect(file,idx):
    s=Path(file).read_text().splitlines()
    assert s[-1].startswith('DONE step') and s[-1].split()[3:-1]==s[-2].split()[2:-1]
    assert all(x.startswith('step ') for x in s[3 if file.startswith('z') else 2:-1])
    t=s[3 if file.startswith('z') else 2:-1]
    vals=[list(map(int,x.split()[1:-1])) for x in t]
    assert all(len(x)==13 and x[idx+1]==0 for x in vals)
    assert all(all(q<=p for q,p in zip(a,b)) for a,b in zip(vals,vals[1:]))
    return [x[0] for x in vals],vals[-1][idx]
 keys=[int(k.split()[1])+5400 for k in reference.splitlines() if k.startswith('A')]
 n=0
 for i in range(7):
    f='aa%d.log'%i
    assert Path(f).read_text().startswith('built 80500 B 5400 one 17400 two 59940 leads 77 group 240 ')
    ids,c=collect(f,10)
    assert ids==keys[i::7]
    n+=c
 print('s=3, A only, 53 of 53 orbits checked, six-row tests',n,', rigid 0')
 print('PM=1, total six-row tests',1506863+275243+n)
 keys=[int(k.split()[0]) for k in Path('pairs.log').read_text().splitlines()[1:]]
 assert len(keys)==277 and sorted(set(keys))==keys
 total=0
 for i in range(7):
    f='z%d.log'%i
    L=Path(f).read_text().splitlines()
    assert L[0].startswith('built 47976 B 11736 one 17136 two 47976 leads 768 group 24 ')
    assert L[2]=='pair_orbits 277'
    ids,c=collect(f,9)
    assert ids==keys[i::7]
    total+=c
 print('PM=0, A-pair orbits checked',len(keys),', six-row tests',total,', rigid 0')
 print('PM=0 and PM=1 combined six-row tests',total+1506863+275243+n)
