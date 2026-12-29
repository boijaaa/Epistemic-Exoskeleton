"""Run from one participant's folder. The data, current round and filenames are controlled externally."""
from pathlib import Path
import csv,hashlib,json,io,sys
from world import ROOT,sequence
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def submit():
    cwd=Path.cwd()
    assert cwd.parent==ROOT/'agents' and cwd.name in ['r','s']
    state=ROOT/('results/ref_'+cwd.name+'.json')
    past=json.loads(state.read_text()) if state.exists() else []
    i=len(past)+1
    if i>12:print('Complete.');return
    for old in past:
        if old['round']>1:assert old['sha']==digest(Path('p%02d.py'%old['round']))
    if i>1:
        path=Path('p%02d.py'%i)
        if not path.exists():print('Please submit '+path.name);return
        assert path.stat().st_size<=3000
        ns={};exec(path.read_text(),ns)
        rule=ns['predict'];sha=digest(path)
    else:rule=lambda x:0;sha=''
    buf=io.StringIO()
    writer=csv.writer(buf,lineterminator='\n')
    writer.writerow(['round']+['x%02d'%j for j in range(24)]+['failed'])
    blocks=sequence(0)
    for k in range(i):
        batch=blocks[k*2]+blocks[k*2+1]
        for x,y,_ in batch:writer.writerow([k+1,*x,y])
    pred=[int(rule(x)) for x,y,e in batch]
    assert set(pred)<={0,1}
    err=sum(p!=y for p,(_,y,e) in zip(pred,batch))
    past.append(dict(round=i,sha=sha,errors=err,pred=''.join(map(str,pred))))
    Path('history.csv').write_text(buf.getvalue(),encoding='utf8')
    state.write_text(json.dumps(past,indent=1)+'\n')
    print('Round',i,'errors',err,'/128; cumulative',sum(v['errors'] for v in past),'/',128*i)
    print('Next submission p%02d.py'%(i+1) if i<12 else 'Complete. No more submissions.')
if __name__=='__main__':submit()
