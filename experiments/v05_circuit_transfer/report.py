from pathlib import Path
import json,csv
ROOT=Path(__file__).resolve().parent
def read(name):
    with (ROOT/'results'/name).open(encoding='utf-8') as f:return list(csv.DictReader(f))
bank=json.loads((ROOT/'source/kosen/stimuli.json').read_text(encoding='utf-8'))['study']
questions={d['examples']:d for d in read('questions.csv') if d['budget']=='0'}
rows={}
for d in read('choose_third.csv'):
    if d['available']=='PQRT' and d['first']=='PT QP':
        q=d['third']
        e=questions[' '.join(sorted(['PT','QP',q]))]
        assert d['final']==e['final']
        rows[q]=dict(answer=bank[q],n=int(e['n']),final=int(e['final']))
assert len(rows)==6 and [q for q,v in rows.items() if v['final']==24]==['RQ']
picks=''.join(f'<button data-q="{q}" aria-pressed="{str(q=="RP").lower()}">{q[0]} → {q[1]}</button>' for q in rows)
html=(ROOT/'report.template').read_text(encoding='utf8').replace('__PICKS__',picks).replace('__ROWS__',json.dumps(rows))
(ROOT/'Epistemic-Exoskeleton-v05.html').write_text(html,encoding='utf-8')
