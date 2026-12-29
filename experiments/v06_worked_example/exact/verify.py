"""Independent coverage calculation, known baseline, counts and examples."""
import csv
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent

def read(f):
    with (HERE/f).open(encoding='utf-8') as src:
        return list(csv.DictReader(src))

def path(task,x,y):
    s=0
    index=0
    output=0
    rows=[]
    for i in range(8):
        a=(x>>i)&1
        b=(y>>i)&1
        entry=(2*s+a) if task=='neg' else (4*s+2*a+b)
        index|=1<<entry
        if task=='add':n=a+b+s
        elif task=='sub':n=a-b-s
        else:n=0-a-s
        bit=n%2
        nxt=int(n<0 or n>1)
        rows.append([task,x,y if task!='neg' else '',i,a,b if task!='neg' else '',s,n,bit,nxt,entry])
        output+=bit<<i
        s=nxt
    assert output==dict(add=x+y,sub=x-y,neg=-x)[task]%256
    return index,rows

def main():
    summary=read('exact.csv')
    distribution=read('distribution.csv')
    coverage=read('coverage.csv')
    assert len(summary)==9
    expected={'neg':(29763,35782,91),'add':(3947700,304402270,0),'sub':(3947700,304402270,0)}
    for record in summary:
        task,arm=record['task'],record['arm']
        n=int(record['examples']);z=int(record['whole_fixed'])
        hist=Counter({int(x['whole_fixed']):int(x['examples']) for x in distribution if (x['task'],x['arm'])==(task,arm)})
        assert sum(hist.values())==n and sum(q*f for q,f in hist.items())==z
        assert sum(f for q,f in hist.items() if q*5>=4*(n-1))==int(record['ge80_examples'])
        if arm=='answer':
            assert (z,int(record['first_fixed']),int(record['unique_examples']))==expected[task]
        if arm!='trace':continue
        counts=Counter(path(task,x%256,x//256)[0] for x in range(n))
        assert counts==Counter({int(x['coverage_mask']):int(x['examples']) for x in coverage if x['task']==task})
        rebuilt=Counter()
        for mask,freq in counts.items():
            score=sum(f for m,f in counts.items() if m&~mask==0)-1
            rebuilt[score]+=freq
        assert hist==rebuilt
        print(task, 'trace checked for', n, 'training words,', n*(n-1), 'ordered pairs')
    with (HERE/'worked.csv').open('w',encoding='utf-8',newline='') as out:
        wr=csv.writer(out,lineterminator='\n')
        wr.writerow(['task','x','y','bit_from_right','xbit','ybit','state_in','local_value','answer_bit','state_out','local_index'])
        for task,x,y in [('add',86,15),('sub',101,15),('neg',6,0)]:
            m,rows=path(task,x,y)
            assert m==(15 if task=='neg' else 255)
            wr.writerows(rows)
if __name__=='__main__':main()
