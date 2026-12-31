"""Build the standalone two-witness figure using the saved raw rows."""
from pathlib import Path
S=Path('rows.txt').read_text().splitlines()
assert len(S)==72
data=[(int(S[i]),S[i+1:i+36]) for i in (0,36)]
page="""<!doctype html>
<html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>規則73 ｜ 同じ32段を見分ける1ビット</title>
<style>
*{box-sizing:border-box}body{margin:0;color:#162724;background:#f6f6ef;font-family:system-ui,"Hiragino Kaku Gothic ProN",sans-serif;line-height:1.8}main{max-width:940px;padding:38px clamp(16px,4vw,45px) 45px;margin:auto}
header{border-top:4px solid #143e39;padding-top:20px}h1,h2,h3{letter-spacing:-.03em;line-height:1.36}h1{font-size:clamp(25px,4.3vw,40px);margin:14px 0}h2{font-size:21px;margin:32px 0 10px}h3{font-size:17px;margin:4px 0 10px}
small,footer{font-size:13px;color:#53655f}strong,.green{color:#00675c}p{margin:8px 0 12px}a{color:inherit}
.label{font:700 12px ui-monospace,monospace;letter-spacing:.16em;color:#00675c}
article{padding:16px 18px;border:1px solid #d7ddd8;border-radius:12px;background:white}
.grid{display:grid;grid-template-columns:1fr 1fr;gap:14px}
svg{display:block;width:100%;height:auto}svg text{font-family:ui-monospace,monospace;fill:#193631}summary{cursor:pointer;color:#00675c;font-weight:bold}
.detail{display:grid;grid-template-columns:1fr 1fr;gap:12px;padding-top:12px}
footer{margin-top:20px;border-top:1px solid #baccc2;padding-top:16px}
@media(max-width:650px){.grid,.detail{grid-template-columns:1fr}article{padding:14px}main{padding-top:22px}}
@media print{body{background:white}article{break-inside:avoid}details{display:none}}
</style><main>
<header><div class="label">RULE 73　 /　HM &amp; ATLAS</div>
<h1>同じ32段を見分ける1ビット</h1>
<p>原点だけ黒で始めた規則73の、異なる二つの時刻です。黒を1、白を0とします。位置3に次の黒が戻るまでの時間は、どちらも32段です。</p></header>
<h2>横に3マスずつ読む</h2>
<p>位置3から24までの8点を、4点ずつに分けます。違うのは最後の位置24です。<strong>2段前の位置27</strong> には、その答えが白黒反転して残っています。</p><div class="grid">"""
def rect(x,y,w,h,b,hl=False,fill=None):
    color=fill or ('#111817' if b=='1' else '#fff')
    stroke='#ce570e' if hl else '#9baea6'
    width=2.6 if hl else .7
    return f'<rect x="{x}" y="{y}" rx="1" width="{w}" height="{h}" fill="{color}" stroke="{stroke}" stroke-width="{width}"/>'
def label(x,y,s,f=12):
    return f'<text x="{x}" y="{y}" text-anchor="middle" font-size="{f}">{s}</text>'
for t,r in data:
    row=r[2][3:25:3];c=r[0][27]
    assert c!=row[-1] and row[:7]=='1110111'
    count=1+int(c)
    page+=f'<article><h3>{t:,}段目　<span class="green">{count}組</span></h3><svg viewBox="0 0 316 92" role="img" aria-label="{row}">'
    for i,b in enumerate(row):
        x=4+38*i+(9 if i>=4 else 0)
        page+=label(x+15,15,3*i+3)+rect(x,24,29,29,b,i==7)+label(x+15,76,b,17)
    page+='</svg>'
    page+=f'<small>位置27を読む時刻は {t-2:,} 段目</small><br><b>追加ビットは {c}　→　位置24は {row[-1]}</b></article>'
page+='''</div>
<h2>同じ4か所で縦に読む</h2>
<p>各列で最初の黒から次の黒までを抜き出すと、二つの時刻で全て一致します。右へ6マス進むと、黒が戻るのは9段早くなります。</p>
<article><svg viewBox="0 0 342 410" style="max-width:450px;margin:auto" role="img" aria-label="位置3、9、15、21の黒の間隔は32、23、14、5段">'''
for i,g in enumerate((32,23,14,5)):
    x=76+i*66
    page+=label(x,15,6*i+3,14)
    for t,r in data:
        assert ''.join(row[6*i+3] for row in r[2:3+g])=='1'+'0'*(g-1)+'1'
    for j in range(g+1):page+=rect(x-19,29+11*j,38,9,'1' if j in (0,g) else '0',j==g)
    page+=label(x,57+11*g,'+'+str(g),14)
for j in (0,5,14,23,32):page+=label(20,37+j*11,'+'+str(j),11)
page+='''</svg><small>上の数字は位置、左は経過段数です。各列は次の黒で表示を止めています。</small></article>
<h2>1ビットを読むのはいつか</h2>
<p>間隔が14、32、50……と18ずつ増える境目でだけ必要です。間隔が18n−4段なら、2段前の位置12n＋3を読み、黒ならn組、白ならn−1組です。</p>
<details><summary>元のセルの全31列を見比べる</summary>
<p>横は位置0〜30、縦は2段前から32段後までです。橙の枠は2段前の位置27と、開始段の位置24です。</p><div class="detail">'''
for t,r in data:
    page+=f'<article><h3>{t:,}段目の前後</h3><svg viewBox="0 0 351 385" role="img" aria-label="{t}段目の前後のセル">'
    for k in (0,3,6,9,12,15,18,21,24,27,30):page+=label(41+10*k,13,k,10)
    for j,row in enumerate(r):
        if j in (0,2,7,16,25,34):page+=label(15,31+j*10,f'{j-2:+}',11)
        for k,v in enumerate(row):page+=rect(36+10*k,23+10*j,9,9,v,(j,k)in ((0,27),(2,24)))
    page+='</svg></article>'
page+='''</div></details><footer>規則73の更新条件は 000・011・110 です。この図で扱うのは、奇数段の同じ行を3マスおきに読む場合です。間隔から組数を復元できます。任意の長さの出現は未証明です。</footer></main></html>'''
Path('../Rule73-Pulse.html').write_text(page)
