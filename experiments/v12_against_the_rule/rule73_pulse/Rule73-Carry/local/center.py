from laws import F, vocab
from collections import deque, defaultdict
from pathlib import Path
if not __debug__: raise RuntimeError
W=vocab()
x0=(1,)+(0,)*8
A={x0}
pending=[x0]
while pending:
    x=pending.pop()
    for r in (0,1,2):
        if (x+(r,))[1:] not in W:continue
        y=(1-x[0],)+F(x+(r,))
        if y not in A:A.add(y);pending.append(y)
seen={}
for line in Path(__file__).with_name("center.txt").read_text().splitlines():
    t,w=map(int,line.split())
    seen[tuple(w//3**i%3 for i in range(7,-1,-1))]=t
for k in (6,7):
    for c in (0,1):
        E={x[:k+1] for x in A if x[0]==c}
        U={x[:k+1] for x in seen if x[0]==c}
        print(k,c,len(E),len(U),max(min(t for w,t in seen.items() if w[:k+1]==x) for x in U),flush=True)
        assert E==U
G=defaultdict(set)
for x in seen:
    G[x[:7]].add((1-x[0],)+F(x))
assert len(G)==499 and sum(len(y) for y in G.values())==651
print('vertices',len(G),'edges',sum(len(y) for y in G.values()))
def good(x):return x not in ((0,0,0,1,0,0,0),(0,2,1,1,1,2,0))
q=deque([[x0[:7]]])
while q:
    p=q.popleft()
    if p[-1] in p[:-1]:break
    for y in sorted(G[p[-1]]):
        if good(y):q.append(p+[y])
print(' '.join(''.join(map(str,x)) for x in p))
def path(words):
    return [tuple(map(int,w)) for w in words.split()]
# The entry is an actual prefix up through the first A and the next 5 ticks.
a=(1,)+(0,)*120
entry=[]
for t in range(99):
    entry.append(a[:7])
    a=(1-a[0],)+F(a)
assert all(good(x) for x in entry[:93])
wait=path("1010101 0101010 1010101")
exit_path=path("1010101 0101010 1010102 0101011 1010100 0101021 1010110 0101001 1010220 0101112 1010001 0102120 1011011 0100100 1022022 0111111 1000000 0211111 1100000 0021111")
assert entry[-1]==wait[0]==wait[-1]==exit_path[0]
assert entry[0]==x0[:7] and entry[-6]==(0,0,0,1,0,0,0)
assert [x[1]==0 for x in entry[-4:]]==[True,False,False,True]
assert [x[1]==0 for x in wait]==[True,False,True]
assert [i for i,x in enumerate(exit_path) if x[1]==0]==list(range(0,17,2))+[19]
for seq in (entry,wait,exit_path):
    assert all(y in G[x] for x,y in zip(seq,seq[1:]))
print('The one-step graph allows k=8+j by repeating the two-step cycle j times.')
