"""Exploratory reanalysis. Keep the contract fixed when recalculating X and compare all masks."""
import csv,json
from collections import Counter
from experiment import OUT,blocks,case,table,jwrite
from guard import audit,ROMAN
from independent import locked_evidence

def main():
    results=Counter()
    for (dataset,k),rows in sorted(blocks().items()):
        for d in [1,2]:
            build=case(dataset,k,d,rows)
            evidence=locked_evidence(build(0)['protocol'])
            target=evidence['treated']-evidence['base']
            for flags in range(1024):
                obj=build(flags); r=obj['report']
                signals=audit(r,obj['protocol'],evidence)
                wrong=r['delta']*evidence['n']!=target*r['n']
                results[signals,wrong,target*r['delta']<0,flags!=0]+=1
    records=[]
    for enabled in range(1024):
        passed=[(count,count*bad,count*flip,count*defect) for (violations,bad,flip,defect),count in results.items()
                if not (enabled&violations)]
        nn,nw,nf,nd=map(sum,zip(*passed))
        records.append(dict(active=enabled,count=enabled.bit_count(),rules=' '.join(s for j,s in enumerate(ROMAN) if enabled>>j&1),
           reports=nn,numerical_error=nw,reversed=nf,defective=nd))
    table('locked_configurations',records)
    print(records[512],records[1023])
if __name__=='__main__': main()
