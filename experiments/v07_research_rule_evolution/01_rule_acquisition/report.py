"""Build an offline, Japanese research note. Only reads the saved tables."""
import csv,json
from pathlib import Path
def read(file):
    with open('results/'+file+'.csv',encoding='utf-8') as f:return list(csv.DictReader(f))
def fmt(x):return f'{int(x):,}'
def rate(n,d):return f'{100*int(n)/int(d):.2f}%'
p=read('paired');f=read('foresight_pairs');fu=read('followup_pairs')
def get(rows,group,a,b,t):
    return next(r for r in rows if r['a']==a and r['b']==b and r['group']==group and int(r['budget'])==t)
def tab(headers,rows):
    return '<table><thead><tr>'+''.join('<th>'+x+'</th>' for x in headers)+'</tr></thead><tbody>'+''.join('<tr>'+''.join('<td>'+x+'</td>' for x in row)+'</tr>' for row in rows)+'</tbody></table>'
def show(group,t):
    r=get(p,group,'free','cap3',t)
    diff=-float(r['diff_pp']);pre='cap' if diff>0 else 'free'
    return f"""<div class="card"><div class="kicker">{'3変数' if group=='test' else '4変数'}　／　追加{t}問まで　／　{fmt(r['n'])}件</div>
<div class="flex"><div>自由選択<strong class="free">{rate(r['hits_a'],r['n'])}</strong>{fmt(r['hits_a'])} 件</div><div>3回上限<strong class="cap">{rate(r['hits_b'],r['n'])}</strong>{fmt(r['hits_b'])} 件</div></div>
<div class="delta">上限を加えた差　<b class="{pre}">{diff:+.2f} ポイント</b><br>95%区間　{ -float(r['hi']):+.2f} ～ {-float(r['lo']):+.2f}</div>
<div class="cut">自由のみ成功 {fmt(r['a_wins'])}　／　上限のみ成功 {fmt(r['b_wins'])}<br>両方成功 {fmt(r['both'])}　／　両方未発見 {fmt(r['neither'])}</div></div>"""
picker=''.join(f'<input type="radio" id="s{t}" name="t" {"checked" if t==6 else ""}><label for="s{t}">{t}問</label>' for t in (4,5,6))
picker+=''.join(f'<div class="cards c{t}">'+show('test',t)+show('transfer',t)+'</div>' for t in (4,5,6))
def contrast(group):
    a=[]
    for label,pa,pb in [('今の1問','free','cap3'),('次の2問','plan','plan_cap3')]:
        r=get(f,group,pa,pb,6)
        row=[label,rate(r['hits_a'],r['n']),rate(r['hits_b'],r['n']),f"{-float(r['diff_pp']):+.2f}"]
        best=1 if float(r['diff_pp'])>0 else 2
        row[best]='<b>'+row[best]+'</b>'
        a.append(row)
    return tab(['判断の範囲','自由選択','3回上限','差（pt）'],a)
def first():
    a=[]
    for t,policy in zip((4,5,6),['2回後に続行','2回後に転換','3回後に転換']):
        r=get(fu,'test','learn'+str(t),'cap3',t)
        a.append([str(t)+'問',policy,rate(r['hits_a'],r['n']),rate(r['hits_b'],r['n'])])
    return tab(['予算','選ばれた指示','選抜版','3回上限'],a)
def options():
    rows=read('summary')
    data=[]
    for k,lab in [('free','自由選択'),('cap1','毎回切り替え'),('cap2','最長2回'),('cap3','最長3回'),('cap4','最長4回'),('cap5','最長5回'),('s00','初回の方向を維持'),('s07','最初の3問の後に必ず交代'),('s28','選抜済みの固定順序'),('learn','観測を使う決定木'),('clock','回数だけの決定木'),('strict_free','比較相手あり・自由'),('strict_cap3','比較相手あり・上限3'),('alpha_free','提案A・自由'),('alpha','提案A・上限3'),('beta','提案B・自由'),('beta_cap3','提案B・上限3')]:
        data.append([lab]+[f"{float(next(r['rate'] for r in rows if r['group']==g and r['policy']==k)):.2f}%" for g in ('test','transfer')])
    return tab(['方式','3変数','4変数'],data)
template=Path('template.html').read_text(encoding='utf-8')
for k,v in [('PICK',picker),('TAB3',contrast('test')),('TAB4',contrast('transfer')),('PRE',first()),('ALL',options())]:
    template=template.replace('@@'+k+'@@',v)
assert '@@' not in template
Path('Switching-After-Three.html').write_text(template,encoding='utf-8')
