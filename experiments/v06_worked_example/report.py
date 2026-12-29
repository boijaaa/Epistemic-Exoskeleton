from pathlib import Path
import csv,json
ROOT=Path(__file__).resolve().parent
def read(f):
    with (ROOT/f).open(encoding='utf8') as h:return list(csv.DictReader(h))
cov={k:{} for k in ['add','sub','neg']}
for r in read('exact/coverage.csv'):
    cov[r['task']][int(r['coverage_mask'])]=int(r['whole_fixed'])
rows=[]
for r in read('exact/worked.csv'):
    if r['task']=='add':
        i=int(r['bit_from_right'])+1
        rows.append(f"""<tr><td>{i}桁目</td><td>{r['xbit']}＋{r['ybit']}＋{r['state_in']}＝{r['local_value']}</td><td>{r['answer_bit']}</td><td>{r['state_out']}</td><td class="new">初出</td></tr>""")
rates={(r['task'],r['learner'],r['mode']):float(r['word']) for r in read('results/summary.csv') if r['k']=='1'}
table=[]
for k,label in [('add','加算'),('sub','減算'),('neg','2の補数')]:
    numbers=[f"{100*rates[k,m,v]:.2f}%" for m in ('joint','retained') for v in ('answer','worked')]
    table.append('<tr><td>'+label+'</td>'+''.join('<td>'+x+'</td>' for x in numbers[:3])+'<td><strong>'+numbers[3]+'</strong></td></tr>')
page=(ROOT/'report.template').read_text(encoding='utf8').replace('__DEFAULT__',''.join(rows)).replace('__COUNTS__',json.dumps(cov)).replace('__MODEL__',''.join(table))
(ROOT/'Epistemic-Exoskeleton-v06.html').write_text(page,encoding='utf-8')
