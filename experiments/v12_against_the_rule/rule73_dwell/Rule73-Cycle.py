"""規則73の壁の観測列を3文字ずつ読む検査。Python 3.10以上、標準ライブラリのみ。

    python3 Rule73-Cycle.py
    python3 Rule73-Cycle.py Rule73-Inheritance.zip

仮定は既存の wall_has, W_big, odd_cells。壁の定理と観測位置は以下を参照。
https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v12_against_the_rule/wall73.lean
時刻7m+3、a=4m-4。幅22のセル a-22,…,a-1 を左から並べ、末尾を y(m) とする。
m>=4 では右の11セルが固定される。左は未知の3セルを全て許し、
奇数位置の黒に隣接する白が含まれる場合だけ除外する。
実際の軌道はグラフの経路に含まれる。残った経路すべての実現は仮定しない。
"""
import sys
import zipfile
from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit("Pythonの -O を外してください。")

def step(s):
    return ''.join('1' if s[i:i+3] in ('000','011','110') else '0'
                   for i in range(len(s)-2))

def build():
    row='0'*128+'1'+'0'*128
    first=[]
    for t in range(32):
        if t%7==3:
            at=128-t+4*(t//7)-4
            first.append(row[at-22:at])
        row=step(row)
    todo=[first[-1]]
    edges={}
    while todo:
        s=todo.pop()
        if s in edges:continue
        edges[s]=set()
        for left in product('01',repeat=3):
            z=''.join(left)+s+'10000000101'
            # The first position is a-25, odd. A missing neighbor is unrestricted.
            if any(z[i]=='1' and ((i and z[i-1]=='0') or z[i+1]=='0')
                   for i in range(0,25,2)):continue
            for _ in range(7):z=step(z)
            assert len(z)==22
            edges[s].add(z)
            todo.append(z)
    for a,b in zip(first,first[1:]):edges.setdefault(a,set()).add(b)
    return edges

g=build()
assert len(g)==2014
print('states',len(g),'edges',sum(map(len,g.values())))
def advance(states,word):
    for b in word:
        states={t for s in states if s[-1]==b for t in g[s]}
    return states

def bits(digits):return ''.join(format(int(x),'03b') for x in digits)
def exists(digits):return bool(advance(set(g),bits(digits)))
digits='1245'
assert {str(i) for i in range(8) if exists(str(i))}==set(digits)
pairs={a+b for a in digits for b in digits if exists(a+b)}
assert pairs=={'11','12','22','24','44','45','51'}
assert not exists('124')
print('allowed pairs',sorted(pairs))
for x,n in zip(digits,(7,8,7,1)):
    assert exists(x*n) and not exists(x*(n+1))
# A block 5 is always followed by a 1 and preceded by a 4 (if defined).
# A further 5 must occur since every constant run is bounded.
# Between consecutive 5s we see 1^a 2^b 4^c with a,c=1..7 and b=2..8.
print('bounds for the distance between 5s, in 3-bit groups: 5..23')
for x in ('1122245','1122445','5112244'):
    assert exists(x) and not exists(x+x)
    print(x,'cannot repeat twice in a row')
if len(sys.argv)>1:
    with zipfile.ZipFile(sys.argv[1]) as z:
        raw=z.read('Rule73-Inheritance/words.bin')
    y=raw.translate(bytes(48+(i&1) for i in range(256))).decode()
    assert len(y)==5500000
    for phase in range(3):
        s=''.join(str(int(y[i:i+3],2)) for i in range(phase,len(y)-2,3))
        runs=s.split('5')[1:-1]
        gaps=Counter(len(r)+1 for r in runs)
        print('phase',phase,'cycles',len(runs),'min/max',min(gaps),max(gaps),
              'most frequent lengths',gaps.most_common(3))
        assert (min(gaps),max(gaps))==(5,22)
        assert all(x+x not in s for x in ('1122245','1122445','5112244'))
