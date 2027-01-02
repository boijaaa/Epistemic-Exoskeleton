"""Block-cover certificates on five-block partitions of 12 points."""
from itertools import combinations
from pathlib import Path
def parse(line):
    row = frozenset(line.split())
    assert len(row) == 5 and ''.join(sorted(''.join(row))) == '0123456789AB'
    assert all(''.join(sorted(b)) == b for b in row)
    return row

def two(rows):
    if not rows: return ('0','0')
    for b in sorted(rows[0]):
        rest=[r for r in rows if b not in r]
        if not rest: return b,b
        common=rest[0].intersection(*rest[1:])
        if common: return b,min(common)
    return None

def minimal(rows):
    rows=list(dict.fromkeys(rows))
    assert two(rows) is None
    for i in range(len(rows)-1,-1,-1):
        test=rows[:i]+rows[i+1:]
        if two(test) is None: rows=test
    assert 3 <= len(rows) <= 15
    for b,c in combinations(set().union(*rows),2):
        assert any(b not in r and c not in r for r in rows)
    result=[]
    for i,r in enumerate(rows):
        others=rows[:i]+rows[i+1:]
        b,c=two(others)
        assert b!=c and not r.intersection((b,c)) and all(b in u or c in u for u in others)
        result.append((' '.join(sorted(r)),b,c))
    return result

if __name__=='__main__':
    Q='01 23 45 67 89 AB'.split()
    merged=[parse(' '.join([b+c]+[x for x in Q if x not in (b,c)])) for b,c in combinations(Q,2)]
    cert=minimal(merged)
    assert len(cert)==15
    print('unrestricted example',len(cert))
    for x in cert: print(*x,sep=' | ')
    T=Path(__file__).with_name('case29.log').read_text().splitlines()
    R=list(map(parse,T[1:9]))
    rejected=list(map(parse,T[10:12]))
    S=[r for r in R if r not in rejected]
    print('local case 29',len(R),'minimal obstruction',len(minimal(R)))
    print('exact case 29',len(S),'cover',two(S))
    assert len(S)==6 and two(S)
