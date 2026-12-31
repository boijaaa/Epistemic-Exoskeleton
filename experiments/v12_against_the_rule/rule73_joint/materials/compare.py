from pathlib import Path
import csv,sys
here=Path(__file__).resolve().parent
root=here
src=Path(sys.argv[1]) if len(sys.argv)>1 else here.parent.parent/'conspiracy'/'results'
def read(name):
    with (src/name).open(encoding='utf-8',newline='') as f:return list(csv.DictReader(f))
def update(s):
    return ''.join(str(73>>int(s[i-1]+s[i]+s[(i+1)%len(s)],2)&1) for i in range(len(s)))
def key(s,T):
    start=s
    phases=set()
    for j in range(T):
        nxt=update(s)
        w=''.join('0' if a=='0' else '1' if b=='0' else '2' for a,b in zip(s[::2],nxt[::2]))
        phases.update(w[k:]+w[:k] for k in range(len(w)))
        s=nxt
    assert start==s
    return min(phases)
periods={row['pattern']:int(row['period']) for row in read("kinds.csv")}
remains={row['pattern'] for row in read("spread.csv") if int(row['left'])>0}
v={int(r[0]):int(r[3]) for r in (x.split() for x in (root/'verdict.txt').read_text().splitlines())}
seen=set()
out=['id,cells,cell_word,clock_word,period,joint_open,conspiracy_open']
for i,row in enumerate((root/'enum.txt').read_text().splitlines(),1):
    n,_,p,_,s=row.split()
    pat=key(s,int(p))
    assert periods[pat]==int(p) and pat not in seen
    seen.add(pat)
    out.append(f'{i},{n},{s},{pat},{p},{int(v[i]<=0)},{int(pat in remains)}')
    if (v[i]<=0)!=(pat in remains):print('different',i,pat)
assert set(periods)==seen and len(seen)==126
print('classes',len(seen),'open',len(remains),'agreements',sum(s.split(',')[-1]==s.split(',')[-2] for s in out[1:]))
s='\n'.join(out)+'\n'
assert (root/'conspiracy.csv').read_text()==s
assert len(remains)==46 and all(row.split(',')[-1]==row.split(',')[-2] for row in out[1:])
