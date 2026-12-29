"""Sensitivity to paper and input-row ordering, no new answers."""
from merge import sets, records, local, stream, GP, SYS, save
from itertools import permutations
def main():
    rows=[]
    for idx in permutations(range(3)):
        for direction in ('forward','reverse'):
            order=tuple(range(8)) if direction=='forward' else tuple(reversed(range(8)))
            corpus=[]
            for qs,_ in sets():
                log,items,_=records(tuple(qs[i] for i in idx),order)
                corpus.append((log,stream(items)))
            for name,p in [('gp22',GP),('systematic',SYS)]:
                for mode in ('pool','checkpoint','split'):
                    n=sum(local(log,s,p,mode=mode)=='10' for log,s in corpus)
                    rows.append(dict(positions=''.join(str(i+1) for i in idx),direction=direction,method=name,
                                     mode=mode,learned=n,total=len(corpus)))
    save('orders.csv',rows)
    for a in ('gp22','systematic'):
        for mode in ('pool','checkpoint','split'):
            x=[r['learned'] for r in rows if r['mode']==mode and r['method']==a]
            print(a, mode, min(x),max(x),sum(x))
if __name__=='__main__':main()
