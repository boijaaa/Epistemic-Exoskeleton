from pathlib import Path
import csv,json
def load(stem):
    with open(f'scores/{stem}.csv',encoding='utf8') as f:return list(csv.DictReader(f))
db={}
for r in load('mean'):
    key='-'.join(r[k] for k in ['split','method','domain'])
    g=db.setdefault(key,dict(n=int(r['seeds']),v={},d={}))
    g['v'][r['arm']]=[float(r[k]) for k in ['H','A','both','Hbit','Abit']]
for r in load('contrasts'):
    if r['metric'] not in ('H','A','both'):continue
    key='-'.join(r[k] for k in ['split','method','domain'])
    db[key]['d'].setdefault(r['comparator'],{})[r['metric']]=[float(r[k]) for k in ['delta','low','high']]
assert len(db)==21
assert round(db['strict-active-circuit']['v']['auto'][1],2)==69.22
rows=[]
for j,r in enumerate(load('local_accuracy')):
    counts=[int(x['H']) for x in load('local_by_phase') if x['arm']=='local' and x['from']==r['from']]
    assert len(counts)==8
    cells=[r['from']+'～'+r['to'],f'{sum(counts):,}',f"{float(r['H_when_disagree_pct']):.2f}%",f"{float(r['shuffled_pct']):.2f}%"]
    rows.append('<tr>'+''.join('<td>'+v+'</td>' for v in cells)+'</tr>')
html=Path('page.html').read_text(encoding='utf8').replace('@@DATA@@',json.dumps(db,separators=(',',':'))).replace('@@ROWS@@',''.join(rows))
Path('AutoTeacher.html').write_text(html,encoding='utf8')
