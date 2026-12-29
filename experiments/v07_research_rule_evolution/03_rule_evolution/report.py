from pathlib import Path
import csv,json
root=Path(__file__).resolve().parent
def load(name):
    with (root/'results'/(name+'.csv')).open(encoding='utf-8') as f:return list(csv.DictReader(f))
rows=load('by_round')
curves={m:[round(float(r['err_pct']),4) for r in rows if r['env']=='ABA' and r['method']==m] for m in ('segment','append')}
labels={'segment':'規則を選び直す','append':'規則を追加するだけ','last_two':'直近2回で選び直す','all_history':'全履歴を一緒に使う','frozen':'初回の規則で固定','pass':'すべて通す','shuffled':'成否の対応を崩す'}
columns={}
for r in load('totals'):
    if r['env']=='ABA':columns[r['method']]=r
def tr(vals):return '<tr>'+''.join('<td>'+str(v)+'</td>' for v in vals)+'</tr>'
table=''.join(tr([labels[k],f"{int(columns[k]['miss']):,}",f"{int(columns[k]['false_alarm']):,}",f"{float(columns[k]['err_pct']):.2f}%"]) for k in ['segment','append','last_two','all_history','frozen','pass','shuffled'])
agent=load('pilot')
probes=load('pilot_probes')
series=[]
for t in range(1,13):
    a,b=[int(r['err']) for r in agent if int(r['turn'])==t]
    series.append(tr([str(t),('初期' if t<5 else '補正あり' if t<9 else '元に戻す'),str(a),str(b)]))
probe_table=''
for t in (2,4,6,8,10,12):
    z=[r for r in probes if int(r['turn'])==t]
    probe_table+=tr([str(t)]+[r[k] for r in z for k in ('budget','depth','sample','tally')])
def chart():
    # All scales fixed, with one value per prequential round.
    out=['<svg viewBox="0 0 650 296" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="24回分の誤判定率。規則を選び直す方式は9回目と17回目の直後に回復する。">']
    x=lambda i:55+24*i
    y=lambda v:254-v*3.53
    colors=['#ebf2f6','#f7eddb','#ebf2f6']
    for i,lab in enumerate(['初期','自動補正あり','元に戻す']):
        out.append(f'<rect x="{43+192*i}" y="36" width="192" height="218" fill="{colors[i]}"/>')
        out.append(f'<text x="{139+192*i}" y="23" text-anchor="middle" font-size="17">{lab}</text>')
    for p in (0,15,30,45,60):
        out.append(f'<path d="M43 {y(p)}H619" stroke="#cbd3d6"/><text x="36" y="{y(p)+5}" font-size="14" text-anchor="end">{p}%</text>')
    for i in (0,3,7,8,11,15,16,19,23):
        out.append(f'<text x="{x(i)}" y="278" font-size="15" text-anchor="middle">{i+1}</text>')
    for name,color in [('append','#b35126'),('segment','#006961')]:
        pts=' '.join(f'{x(i)},{y(v):.3f}' for i,v in enumerate(curves[name]))
        out.append(f'<polyline points="{pts}" stroke="{color}" stroke-width="3" fill="none" stroke-linejoin="round"/>')
        for i,v in enumerate(curves[name]):
            out.append(f'<circle cx="{x(i)}" cy="{y(v):.3f}" r="3" fill="{color}"><title>{i+1}回目 {labels[name]} {v:.2f}%</title></circle>')
    return ''.join(out)+'</svg>'
rates={m:[int(columns[m][k]) for k in ['miss','false_alarm']] for m in ('segment','append')}
template=(root/'template.html').read_text(encoding='utf8')
for k,v in {'CURVES':json.dumps(curves),'RATES':json.dumps(rates),'TABLE':table,'AGENT':''.join(series),'CHART':chart(),'PROBE':probe_table}.items():
    template=template.replace('@@'+k+'@@',v)
assert '@@' not in template
(root/'Research-Rule-Learning.html').write_text(template,encoding='utf8')
