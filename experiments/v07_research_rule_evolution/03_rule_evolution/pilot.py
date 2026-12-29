"""Replay stored AI submissions. Does not call a language model or need API credentials."""
import csv,hashlib,json,ast
from pathlib import Path
from world import make,sequence,ROOT
from extras import decisions
from run import OUT,write,record,probe,jsonwrite

def read_policy(actor,turn):
    if turn==1:return lambda x:0,''
    p=ROOT/'agents'/actor/('p%02d.py'%turn)
    source=p.read_text(encoding='utf8')
    tree=ast.parse(source)
    for n in ast.walk(tree):
        if isinstance(n,(ast.Attribute,ast.Import,ast.ImportFrom)):raise ValueError(n)
        if isinstance(n,ast.Call):
            assert isinstance(n.func,ast.Name) and n.func.id in ['int','abs','sum','min','max','zip','any']
    ns={'__builtins__':dict(int=int,abs=abs,min=min,max=max,zip=zip,sum=sum,any=any)}
    exec(compile(tree,str(p),'exec'),ns)
    return ns['predict'],hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    stream=sequence(0)
    scores=[];probes=[];tests=[];pairs=[];out={}
    for actor in ('r','s'):
        audit=json.loads((OUT/f'ref_{actor}.json').read_text())
        assert len(audit)==12
        with (ROOT/'agents'/actor/'history.csv').open(encoding='utf8') as f:
            allrows=list(csv.reader(f))[1:]
        assert len(allrows)==1536
        checkpoints=[]
        for i,r in enumerate(audit):
            t=i+1
            fn,digest=read_policy(actor,t)
            assert digest==r['sha']
            batch=stream[2*i]+stream[2*i+1]
            assert [[int(v) for v in row] for row in allrows[128*i:128*(i+1)]]==[[t,*x,y] for x,y,_ in batch]
            assert ''.join(str(fn(x)) for x,y,e in batch)==r['pred']
            h=record(fn,batch)
            assert h['err']==r['errors']
            scores.append(dict(actor=actor,turn=t,**h))
            probes.append(dict(actor=actor,turn=t,**probe(0,fn,make(0,300,128,'A','test',rate=0))))
            if t in (4,8,12):
                checkpoints.append(fn)
                for split in ('test','transfer'):
                    tests.append(dict(actor=actor,turn=t,split=split,**record(fn,make(0,99+2*t,384,'B' if t==8 else 'A',split))))
        for z in decisions(0,checkpoints):pairs.append(dict(actor=actor,**z))
        out[actor]={k:sum(r[k] for r in scores if r['actor']==actor) for k in ['n','err','miss','false_alarm']}
    for name,rows in zip(('pilot','pilot_probes','pilot_unseen','pilot_pairs'),[scores,probes,tests,pairs]):write(name,rows)
    jsonwrite('pilot_summary',out)
    print(out);print(pairs)
if __name__=='__main__':main()
