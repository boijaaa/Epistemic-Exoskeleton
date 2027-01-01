"""Independent check, python3 audit72.py path/to/relay."""
import sys,subprocess,itertools,pathlib,tempfile
from functools import lru_cache
P=pathlib.Path(sys.argv[1]).resolve()
def words(q):
    def gen(x):
        if len(x)==q:
            if all(w not in x+x+x for w in ('000','11','10101')):
                yield min(x[i:]+x[:i] for i in range(len(x)) if x[i]=='1')
            return
        for b in '01':
            t=x+b
            if not t.endswith(('000','11','10101')):yield from gen(t)
    return set(gen(''))
w=words(72)
observed=(P/'72.in').read_text().split()
assert sorted(w)==sorted(observed) and len(w)==4835
def read(name):
    rec=[s.split()for s in (P/name).read_text().splitlines()]
    assert len(set(x[0]for x in rec))==len(rec)
    return {a:(int(b),int(c))for a,b,c in rec}
full=read('72.out')
extras=read('hard72.out')
assert w==set(full)
assert len(extras)==3 and set(extras)=={a for a,(n,p)in full.items()if n<0}
full.update(extras)
survive=[a for a,(n,p)in full.items()if n<0]
assert survive==['100100101001010010'*4]
assert min(k for k in range(1,73)if survive[0]==survive[0][k:]+survive[0][:k])==18
print('Enumeration and coverage OK, 4835 total. Unresolved:',survive[0],flush=True)
def one(s):
    return ''.join('1'if s[j:j+3]in ('000','011','110')else'0' for j in range(len(s)-2))
@lru_cache(None)
def literal(s):
    for _ in range(7):s=one(s)
    return s
def legal(s):
    return all(s[i:i+2]!=('10' if (len(s)-i)%2 else '01') for i in range(len(s)-1))
def binwords(d):
    return [''.join(x)for x in itertools.product('01',repeat=d)]
def brute(n):
    a=[x for x in binwords(n) if legal(x)]
    return {x:{literal(b+x+'10000000101') for b in binwords(3) if legal(b+x)} for x in a}
def alive(G,word):
    # Request a full closed walk from each possible state. No inductive widening.
    c=0
    for j in range(len(word)):
        v=word[j:]+word[:j]
        for s in G:
            if s[-1]!=v[0]:continue
            S={s}
            for b in v[1:]+v[:1]:
                S={t for u in S for t in G[u] if t in G and t[-1]==b}
                if not S:break
            c+=s in S
    return c
cases=sorted(set.union(*(words(k)for k in range(3,18)))|{'001','000','011','10101','00101','10010100'})
answers={}
for d in range(2,11,2):
    g=brute(d)
    for v in cases:answers[v,d]=alive(g,v)
for program in ['lifts.cpp','sparse.cpp']:
    src=(P/program).read_text().split('int main(int argc,char**argv)')[0]
    src+="""
int main(){
 lookup();for(int i=0;i<65536;i++)cout<<out2[i];
 cout<<"\\n";string w;while(cin>>w){
  Node base{};base.front=0b10000000101;Stage g(w.size(),{base});
  bool gone=false;
  for(int d=2;d<=10;d+=2){
    int z=0;if(!gone){grow(g,d,w);z=prune(g);gone=z==0;}
    cout<<w<<" "<<d<<" "<<z<<"\\n";
  }
 }
}
"""
    with tempfile.TemporaryDirectory()as tmp:
        exe=tmp+'/audit'
        subprocess.run(['g++','-O2','-std=c++17','-x','c++','-','-o',exe],input=src,text=True,check=True)
        lines=subprocess.check_output([exe],input='\n'.join(cases)+'\n',text=True).splitlines()
    assert len(lines[0])==65536
    for i,b in enumerate(lines[0]):assert int(literal(f'{i:016b}'),2)==int(b)
    assert {(w,int(d)):int(r)for w,d,r in (line.split()for line in lines[1:])}==answers
    print(program,'all 65536 direct updates and',len(answers),'phase-graph counts match literal direct tests')
