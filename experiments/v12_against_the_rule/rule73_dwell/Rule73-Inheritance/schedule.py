"""Maximal count of strictly increasing A witnesses after the prescribed first one."""
import csv
from pathlib import Path
z=Path('words.bin').read_bytes()
y=z.translate(bytes(48+(i&1)for i in range(256)))
V=y[534350:534350+254]
cut=838886
rows=[]
for rec in list(csv.reader(open('matches.csv',newline='')))[1:]:
    d,mode,i,j,end=rec
    if mode!='A':continue
    d,i,j,end=map(int,[d,i,j,end])
    if d<=254:continue
    s=next((h for h in range(254)if y[i+d-1-h]!=V[-1-h]),254)
    rows.append((d,i+d,j+d,s))
def choose(length,cut,suffix):
    poss=[]
    for d,a,b,s in rows:
        if d>=length and min(a,b)-length>=cut and abs(a-b)>length and s>=suffix:
            poss.append((max(a,b)+1,d,a-length,b-length,s))
    if not poss:return None
    return min(poss)
for k in [7,11,12,21,22,31,32]:
    start=cut; d=255; series=[]
    while True:
        event=choose(d,start,k)
        if not event:break
        series.append((d,event))
        start=event[0];d+=1
    print('suffix',k,'new stages',len(series),'(length,(end,maximal,start0,start1,suffix))',series)
