"""Render local, self-contained report after scoring. No server or web assets."""
from pathlib import Path
import csv, json
import numpy as np
from tasks import data,hidden_cols
from run import ARMS
db={}
for d in ('results','strict_results','probes','strict_probes'):
    for name in ('mean','diff'):
        with open(f'{d}/{name}.csv',encoding='utf8') as f:
            for r in csv.DictReader(f):
                if r['arm'] not in ['pre','solo','fixedH','fixedA','fixed','alt','block','altA','altH','blockA','blockH']:continue
                key='-'.join([d,r.get('config','main'),r['layout'],r['test']])
                rec=db.setdefault(key,dict(m={},d={}))
                if name=='mean':
                    rec['m'][r['arm']]=[round(float(r[w]),7) for w in ['H','A','both','Hbit','Abit']]
                elif r['arm']=='alt' and r['score'] in ('H','A','both'):
                    rec['d'].setdefault(r['control'],{})[r['score']]=[round(float(r[w]),7) for w in ['delta','lo','hi']]
near,_,_=data()
with np.load('strict_results/main_12_1.npz') as z:
    j=int(np.where(z['ids']==154)[0][0])
    cols=hidden_cols(z['q'][0])
    errors=np.unpackbits(z['pred'][:,0,:,j],axis=-1)!=near[154,cols]
    misses=[[cols[x].tolist() for x in case] for case in errors]
    assert misses==[[[31],[31]],[[31],[4]],[[31],[]],[[],[4]],[[],[]],[[31],[]],[[31],[]],[[31],[]]]
    assert list(near[154,[4,31]])==[0,1]
assert len(list(csv.DictReader(open('strict_results/unique_gains.csv'))))==4
template=Path('report_template.html').read_text(encoding='utf8')
Path('Turntaking.html').write_text(template.replace('@MEASUREMENTS@',json.dumps(db,separators=(',',':'))),encoding='utf8')
