"""Build an offline report for the bundled experiment."""
from diagnostics import table
from pathlib import Path
import json
data={}
for r in table('means.csv'):
    rec=data.setdefault(r['mode']+'-'+r['task'],{'mean':{},'diff':{}})
    rec['mean'][r['method']]=[float(r[k]) for k in ['H','A','joint','Hbit','Abit']]
for r in table('differences.csv'):
    if r['method']!='gain' or r['metric'] not in ['H','A','joint']:continue
    rec=data[r['mode']+'-'+r['task']]
    rec['diff'].setdefault(r['comparison'],{})[r['metric']]=[float(r[k]) for k in ['diff','low','high']]
assert len(data)==6
assert [round(x,2) for x in data['active-ordinary']['mean']['gain'][:3]]==[7.46,54.91,6.46]
assert [round(x,2) for x in data['active-ordinary']['mean']['old'][:3]]==[8.45,56.59,7.56]
phase=[r for r in table('phases.csv') if r['method']=='gain']
def plot():
    body=''
    for h,a in zip(phase[:4],phase[4:]):
        x,y=int(h['count']),int(a['count'])
        z=3840-x-y
        vals=[x,y,z]
        title=' ／ '.join(f'{n:,}件' for n in vals)
        bars=''.join(f'<i class="c{j}" style="width:{val/38.4}%">{val/38.4:.1f}%</i>' for j,val in enumerate(vals))
        body+=f'<div class="line"><b>{h["start"]}～{h["end"]}回</b><div title="{title}" class="bar">{bars}</div></div>'
    return body
template=Path('template.html').read_text(encoding='utf8')
Path('TeachingGain.html').write_text(template.replace('@@DATA@@',json.dumps(data,separators=(',',':'))).replace('@@PLOT@@',plot()),encoding='utf8')
