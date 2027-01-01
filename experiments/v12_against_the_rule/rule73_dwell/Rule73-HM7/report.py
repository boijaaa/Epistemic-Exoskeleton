import csv
from pathlib import Path
def read(s):
    with open(s+'.csv') as f:return list(csv.DictReader(f))
W=read('witness')
def plot(key):
    parts=['<svg viewBox="0 0 590 88" role="img" aria-label="時刻順に49列。各列は壁のすぐ内側の7マス">']
    for j,r in enumerate(W):
        for i,b in enumerate(r[key][::-1]):
            x=1+12*j; y=2+12*i
            fill='#19384b' if b=='1' else '#e5edf0'
            parts.append(f'<rect x="{x}" y="{y}" width="11" height="11" rx="1" fill="{fill}" />')
    parts.append('<rect x="576" y="73" width="13" height="13" fill="none" stroke="#d6481f" stroke-width="2.5"/></svg>')
    return ''.join(parts)
def table(headers, rows):
    return '<div class="tab"><table><thead><tr>'+''.join('<th>'+i+'</th>' for i in headers)+'</tr></thead><tbody>'+''.join('<tr>'+''.join('<td>'+ (f'{int(v):,}' if str(v).isdigit() else str(v))+'</td>'for v in row)+'</tr>'for row in rows)+'</tbody></table></div>'
sc=read('scales')
scale=table(['ずらす段数','壁側の点数','壁側の一致','中心側の一致'],[[y['physical_lag'],y['samples'],y['matching_starts'],c['matching_starts']] for c,y in zip(sc[::2],sc[1::2])])
ws=read('widths')
width=table(['内側の幅','7段ごと','全7位相'],[[a['depth'],a['matching_starts'],b['matching_starts']] for a,b in zip(ws[::2],ws[1::2])])
doc="""<!doctype html><html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Rule73｜7段ずつ読み替えると、どこまで同じか</title>
<style>
*{box-sizing:border-box}body{margin:0;color:#183447;background:#f4f6f5;font:16px/1.86 system-ui,sans-serif}
main{max-width:820px;margin:auto;background:white;padding:clamp(18px,5vw,52px)}
header{border-top:5px solid #126e67;padding-top:21px}h1,h2,h3{line-height:1.48;text-wrap:balance}h1{font-size:clamp(25px,5vw,36px);letter-spacing:-.03em;margin:.4em 0}
h2{font-size:22px;margin:2em 0 .5em;padding-top:1em;border-top:1px solid #b4cbcb}
h3{font-size:17px;color:#126e67;margin:1.7em 0 .3em}p{margin:.8em 0}a,b,strong,.over{color:#09665e}
.over{font:700 13px/1.6 system-ui;letter-spacing:.11em}.lead{font-size:18px}
aside{background:#e9f5f2;border-left:3px solid #138275;padding:12px 18px;margin:1em 0}
code{font: .94em ui-monospace,monospace;background:#eff3f5;padding:.1em .25em;overflow-wrap:anywhere}figure{margin:20px 0}svg{width:100%;display:block;margin:.3em 0 1em}figcaption,small{font-size:14px;color:#4c6270}table{border-collapse:collapse;width:100%;font-variant-numeric:tabular-nums;font-size:15px}
td,th{text-align:right;padding:.43em .65em;border-bottom:1px solid #dce4e6;white-space:nowrap}th{color:white;background:#1b4353;font-weight:500}tbody tr:nth-child(even){background:#f2f7f7}.tab{overflow:auto}
ol{padding-left:1.4em}li{margin:.55em 0}.formula{font-family:Georgia,serif;text-align:center;font-size:1.15em}
@media(max-width:540px){table{font-size:13px}td,th{padding:.42em .32em}body{font-size:15px}}
@media print{body,main{padding:0;background:white}figure,table,aside{break-inside:avoid}h2,h3{break-after:avoid}*{print-color-adjust:exact}}
</style>
<main><header><div class="over">RULE 73　/　HM/ATLAS　/　BASE 7</div>
<h1>7段ずつ読み替えると、<br>どこまで同じか</h1>
<p class="lead">壁のすぐ内側の1マスを追うと、<strong>49段ぶんの記録は直後に繰り返せません。</strong>ところが343段ぶんでは、同じ記録が2回続く場所があります。</p>
</header>
<aside>黒1マスから始めた軌道の時刻0〜5,764,800を計算しました。49段の制約は全時刻に対する有限列挙の結果です。343段の例は局所的で、中心全体の周期性や「足す型」の有無は未決です。</aside>
<h2>1　7マス目に残った違い</h2>
<p>時刻1,253,094から、7段進むたびに右へ4マス移動し、壁のすぐ内側を49回読みました。次の49回と比べます。図は右へ行くほど後の時刻、上から下へ行くほど壁から内側に離れます。濃い色が黒です。</p>
<figure><small>前半　1,253,094段から</small>@PLOT1
<small>後半　1,253,437段から（343段後・右へ196マス）</small>@PLOT2
<figcaption>上の6行は全294点が一致。7行目も48点が一致し、右下の赤枠だけが変わります。各列は7段ごとの標本で、間の6段は描いていません。</figcaption></figure>
<p>最後の列を内側から壁へ読むと、時刻1,253,430の位置716,233〜716,239が <code>0111111</code>、時刻1,253,773の位置716,429〜716,435が <code>1111111</code>。343点のうち異なるのは1点です。</p>
<h2>2　「横・横・縦」をどう使ったか</h2>
<p>Rule73では、左・中央・右の色が <code>000</code>、<code>011</code>、<code>110</code> のときだけ次の中央が黒になります。初期状態は原点だけ黒の無限直線です。黒を1、白を0とし、時刻 t、位置 x の値を X(t,x) とします。</p>
<p>既存の壁の定理によると、時刻 t = 7m + 3 には位置 a = 4m − 4 から <code>100000</code> が始まります。そこで壁そのものを避け、1マス内側を次のように記録しました。</p>
<div class="formula">y<sub>m</sub> = X(7m + 3, 4m − 5)</div>
<p>中心は必ず交互に反転するため、比較用に中心から右へ2マスの C(t) = X(t, 2) も毎段記録しました。最初の数回は壁の起点が負の座標にあり、式どおりに読みます。</p>
<ol><li><b>横1</b>　長さ L = 7ᵏ 段の区間を取り、壁側は L/7 点、中心側は L 点を読みます。</li>
<li><b>横2</b>　直後の同じ長さの区間を読みます。</li>
<li><b>縦</b>　同じ位相を重ねます。壁側は右へ 4L/7 マス補正し、中心側は固定します。比較可能な開始点を1標本ずつ動かします。</li></ol>
<p>元の<a href="https://github.com/boijaaa/Aion-Kairos/tree/main/v0.7/hm-atlas">HM/ATLAS</a>から借りたのは、2回読んだ後に同じ位置で組み替える操作です。7の根拠は壁の移動です。規則番号73の7進表記には依存しません。</p>
<h2>3　なぜ49段では繰り返せないか</h2>
<p>黒の出現間隔を y で数えると、<strong>必ず2回か3回です。2回の間隔は2度連続しません。</strong> 元の時間では14段か21段で、14段の次は必ず21段です。</p>
<p>つまり <code>11</code>、<code>000</code>、<code>10101</code> が禁止されます。この3条件を満たす長さ11の列は17種類。どれも先頭4文字と7文字後の4文字が違います。長さ14では29種類あり、前半と後半の7文字は少なくとも2か所で違います。</p>
<aside>したがって y を7点ずらすと、連続一致は最大3点です。実際に m = 4 から <code>0101001010</code> が現れ、先頭の <code>010</code> と末尾の <code>010</code> が一致します。最小2か所の違いも m = 0 で達成します。</aside>
<h3>禁止列を全時刻で排除する手順</h3>
<ol><li><a href="https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v12_against_the_rule/wall73.lean">既存のLeanファイル</a>の wall_has と W_big より、m ≥ 4 で a からの17マスは <code>10000000101011100</code>。odd_cells より、奇数位置が黒なら両隣も黒です。</li>
<li>状態を a−10 から a−1 の10マスとします。m = 4 の実値は <code>0000001000</code>。左に3マスを全通り補い、奇数位置の条件に反するものだけを捨てます。右には既知の11マスを置きます。</li>
<li>24マスを毎段両端1マスずつ縮めて7段進めると、a−6 から a+3 の10マスが残ります。これはちょうど次の壁の内側10マスです。初期状態から遷移を閉じると36状態、61種類の矢印になります。</li>
<li>各状態の末尾を読み、全経路の長さ2・3・5の語から禁止列を排除します。m = 0〜3 から始まる語は黒1マスから直接検査しました。左側を毎回自由に選んでいるので、実際の軌道はこのグラフに必ず含まれます。逆は仮定しません。</li></ol>
<p>壁の前提は既存の証明を使用し、追加部分は Python の有限列挙で検査しました。追加部分のLean形式化や先行研究の網羅調査は行っていません。</p>
<h2>4　7倍ずつ広げた結果</h2>
<p>表は、直後の区間と全点が一致する<b>開始位置の数</b>です。同じ長い一致区間に重なる開始位置も数えます。壁側と中心側の標本密度が異なるため、数をそのまま確率として比較することはできません。</p>
@SCALE
<p>壁側の343段では、比較可能な823,446か所のうち41か所が一致しました。連続する開始位置をまとめると10区間です。m が49の倍数の開始位置だけに限ると1か所（m = 405,573）でした。中心側で49段の一致があったのは4区間です。2,401段以上の0件は今回の計算範囲内の結果です。</p>
<h3>343段で、見る幅と頻度を増やす</h3>
<p>7段ごとの標本から、間の6段にも観測を広げました。位相 r = 0…6 について時刻 7m+3+r に、位置 a+uᵣ−1 から内側へ読みます。u = (0,1,1,1,2,3,3) は既知の壁の7段分を局所更新し、固定部分のすぐ隣を追うために選んだ補正です。</p>
@WIDTH
<p>全7位相では、幅4マスで343段すべてが一致する開始位置が4か所あり、幅5マスで0件になりました。各幅の一致数は7段ごとで823,446か所、全位相で823,445か所を調べた値です。幅の限界が将来も続くことは示していません。</p>
<p>1マス幅の7位相は、b = yₘ、c = yₘ₊₁ とすると常に (b, b, 1−b, 1−c, c, c, 1−c) です。可能な形は <code>1101001</code>、<code>0010110</code>、<code>0011001</code> の3種類。7点すべてが独立した情報を持つわけではありません。</p>
<h2>5　7進数の下の桁をそろえるとどうなるか</h2>
<p>同じ長さの反復とは別に、下 k 桁が同じ時刻だけを集めます。各観測列 f について、余り r ごとに f(7ᵏn+r) を n = 1〜48 まで並べ、48ビットを完全比較しました。</p>
<p>中心側 C は k = 0〜6 の累計<strong>137,257列</strong>、壁側 y は k = 0〜5 の累計<strong>19,608列</strong>がすべて異なりました。各系列内で、異なる桁数もまとめて比較しています。</p>
<p>この結果は、添字を7進数の下位桁から読み、最後の状態で色を返す決定性有限オートマトンの状態数に下限を与えます。二つの下位桁列が同じ状態に着けば、同じ正整数 n の桁を続けて読んだ出力は常に一致するはずです。48個のうち一つでも違えば、その二状態は統合できません。</p>
<p>この下限は読み順と出力列を限定したものです。上位桁から読む場合や、他の表現での自己相似性まで排除しません。近傍のずらし幅との相関値は controls.csv に収録しました。有限の一致から、7の累乗に特有の無限の階層構造があるとは判断できません。</p>
<h2>検算と再現</h2>
<p>通常の3マス更新と、<a href="https://github.com/boijaaa/Epistemic-Exoskeleton/tree/main/experiments/v12_against_the_rule/clocks">時計の列</a>による独立計算で、全時刻の保存窓を照合しました。保存したのは中心側64マスと移動する窓2本で、負の開始座標を持つ窓は欠測扱いとし、必要な初期値は左右対称性から得ています。</p>
<p>同梱の proof.py だけで禁止列と49段の制約を確認できます。analyze.py は圧縮した観測記録を読み、集計表を再生成します。黒1マスからの再計算手順は README.md にあります。</p>
</main></html>"""
Path('Rule73-HM7.html').write_text(doc.replace('@PLOT1',plot('word7')).replace('@PLOT2',plot('word7_second')).replace('@SCALE',scale).replace('@WIDTH',width),encoding='utf8')
