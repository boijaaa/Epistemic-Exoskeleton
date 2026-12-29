"""Build a standalone Japanese report using the verified CSV records."""
import csv
from pathlib import Path
import json

base=Path(__file__).resolve().parent
def read(name):
    with (base/'results'/name).open(encoding='utf8', newline='') as f:
        return list(csv.DictReader(f))

lineage=read('lineage.csv')
curve=read('epochs.csv')
trace=read("xor_trace.csv")
svg='<svg viewBox="0 0 660 255" role="img" aria-label="学習時の誤りが最少だった試行の世代と未知の3入力演算子の再現数">'
for n in (0,50,100,150,186):
    y=217-n
    svg+=f'<path stroke="#ccd8d8" d="M49 {y}H640"/><text x="40" y="{y+5}" text-anchor="end">{n}</text>'
for i in (0,16,32,48,64,80):
    svg+=f'<text x="{50+7.35*i}" y="244" text-anchor="middle">{i}</text>'
xy=' '.join(f'{50+7.35*i:.2f},{217-int(row["n3"])}' for i,row in enumerate(lineage))
svg+='<polyline fill="none" stroke="#077867" stroke-width="3" points="'+xy+'"/>'
svg+='<circle id="point" cx="226.4" cy="59" r="6.5" fill="#c15c27" stroke="white" stroke-width="1.5"/></svg>'
web="""<!doctype html><html lang="ja"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>更新手順は失敗から生まれるか｜Epistemic Exoskeleton v0.4</title>
<style>
*{box-sizing:border-box}body{margin:auto;background:#f5f5f1;color:#193342;font:16px/1.78 system-ui,'Yu Gothic',sans-serif}main{width:min(92%,840px);margin:32px auto 64px}h1,h2{line-height:1.35;margin:.5em 0}h1{font-size:clamp(26px,4.7vw,44px);letter-spacing:-.035em}h2{font-size:clamp(20px,3.3vw,26px)}
p{margin:.65em 0}section{border-top:1px solid #c0cbcb;padding:22px 0 26px}header{padding-bottom:18px}.tag{font:700 13px/1.5 system-ui;letter-spacing:.08em;color:#08695f}.row{display:flex;justify-content:space-between;align-items:center;gap:8px;flex-wrap:wrap}.hint,small{color:#49606c;font-size:14px}strong{color:#006e61}.box{border-radius:10px;background:#fff;border:1px solid #d5dfdf;padding:15px 21px}.note{background:#e4f0ec;border-left:4px solid #087764;padding:12px 15px}.warn{color:#944424;background:#faece1;border-left:4px solid #bc5d2c;padding:12px 15px}
td,th{text-align:right;padding:9px 5px;border-bottom:1px solid #cbd5d5}td:first-child,th:first-child{text-align:left}table{width:100%;border-collapse:collapse;font-size:15px;font-variant-numeric:tabular-nums}th{font-weight:600;color:#506370}svg{width:100%;display:block;font-size:18px;fill:#526771}input{width:100%;accent-color:#007062;cursor:pointer}code{overflow-wrap:anywhere;font-family:ui-monospace,monospace;font-size:.95em}output{color:#007062;font-variant-numeric:tabular-nums;font-weight:700}.big{font-weight:700;font-size:clamp(20px,3.2vw,26px);color:#00685e}details{margin-top:1em}summary{cursor:pointer;color:#05665c}footer{font-size:13px;color:#4c6270}#formula{display:block;min-height:2em}
@media(max-width:600px){main{margin-top:18px}body{font-size:15px}.box{padding:12px}table{font-size:13px}th,td{padding:8px 3px}.tag{font-size:11px}}
@media print{body{background:white}input{display:none}section,.box{break-inside:avoid}}
</style><main>
<header><div class="row tag"><span>EPISTEMIC EXOSKELETON</span><span>v0.4　実験記録</span></div>
<h1>更新手順は失敗から生まれるか</h1>
<p>前回は人が用意した手続きで、空の真理値表に値を入れた。今回はその手続きを外した。正誤を受け取った後に、状態をどう変えるか。その数式自体を探索した。</p>
<p class="note"><strong>変異と選抜を繰り返した24試行のうち、1試行で2入力の論理演算16種類をすべて学び直せた。</strong> 作った演算子を消しても、同じ更新式を別の課題で使えた。ただし、ランダムな初期状態からの獲得は不安定だった。</p></header>
<section><h2>1　更新手順を残し、学んだ答えを消す</h2>
<p>3入力すべてに依存する218個の論理関数を、手順を選ぶための32個と、選抜に使わない186個に分割した。どの課題も重みをゼロに戻してから始め、手順の良し悪しは学習中の累積誤りだけで決めた。</p>
<div class="box"><div class="row"><b>進化探索の試行22</b><span class="hint">横軸は世代、縦軸は転用成功数</span></div>__SVG__
<label for="stage">第 <output id="g">24</output> 世代</label><input type="range" id="stage" min="0" max="80" value="24">
<div class="row"><span>未知の3入力演算　<output id="hit">158</output> / 186</span><span>選抜中の誤り　<output id="miss">571</output> / 2,048</span></div>
<code id="formula"></code><small>各世代までの最良式を、選抜後に保留課題で評価した。スライダーで時点を変えられる。学習成績で選ばれた1試行の軌跡である。</small></div>
<p>第0世代の転用成功は0件、第16世代は71件、第24世代は158件、第80世代は181件。他の23試行では3入力の転用成功はそれぞれ最大1件だった。</p></section>
<section><h2>2　別の探索でも更新式が見つかった</h2>
<p>同じ材料で加算・減算・乗算を最大5回使う式を列挙した。動作が重複するものをまとめ、230,768種類を比較した結果、次の式が残った。</p>
<div class="box"><div class="big">w′ = w − e × x × (2p − e)</div><small>w は現在の重み、x は特徴の値、p は予測、e は失敗時に1。最後に重みを −12 から 12 に収める。</small></div>
<table><thead><tr><th>結果</th><th>e</th><th>p</th><th>更新内容</th></tr></thead><tbody><tr><td>正解</td><td>0</td><td>0 または 1</td><td>維持</td></tr><tr><td>0と予測して失敗</td><td>1</td><td>0</td><td>特徴の値を加算</td></tr><tr><td>1と予測して失敗</td><td>1</td><td>1</td><td>特徴の値を減算</td></tr></tbody></table>
<p>この式は上限処理付きのパーセプトロン更新と等価。正解時に更新を止める処理も、誤りに応じた修正方向も探索で決まった。進化探索の試行22では、特徴が0のときも動く別の式が残った。</p>
<details><summary>系統探索で見つけた式がXORを作るまでの6回</summary><table><thead><tr><th>回</th><th>入力</th><th>予測</th><th>結果</th><th>更新後の出力列</th></tr></thead><tbody>__T__</tbody></table><p class="hint">列の順は00、01、10、11。6回目に得た重みは切片・変数0・変数1・AND・ORの順で 0、0、0、−1、1。OR の値から AND の値を引いた結果が正なら1を返す。</p></details></section>
<section><h2>3　転用の対照実験</h2>
<table><thead><tr><th>条件</th><th>1入力<br>全4種</th><th>2入力<br>全16種</th><th>3入力<br>保留186種</th></tr></thead><tbody>
<tr><td>進化探索の中央値</td><td>1.5</td><td>2</td><td>0</td></tr><tr><td>進化探索の試行22</td><td>4</td><td>16</td><td>181</td></tr><tr><td>系統探索</td><td>4</td><td>16</td><td>180</td></tr><tr><td>誤りを別課題と交換</td><td>4</td><td>0</td><td>0</td></tr><tr><td>誤りを常に0に固定</td><td>1</td><td>1</td><td>0</td></tr><tr><td>切片以外の負の重みを禁止</td><td>3</td><td>6</td><td>8</td></tr></tbody></table>
<p class="hint">下3行は系統探索で得た式への介入。転用先の各入力を16周し、1つでも誤れば不成功とした。系統探索の式では提示順を30通り変えても2入力は毎回16/16だった。</p>
<p>周回を32回まで延ばすと、系統探索では3入力の184/186を学び直せた。残った2件は偶奇判定とその反転。今回の回路は最大2入力までの組合せを足す構成なので、3入力の偶奇を完全には表せない。</p></section>
<section><h2>4　少数の観測から規則を絞れるか</h2>
<p>前回と同じく、8変数のうちどの2つがXORの対象かを伏せた。系統探索の式を固定して、各条件で観測例を16周した。</p>
<table><thead><tr><th>異なる観測数</th><th>重み ±12</th><th>重み ±1,024</th><th>拡大後の<br>未観測正答率</th></tr></thead><tbody><tr><td>32</td><td>0/200</td><td>0/200</td><td>70.58%</td></tr><tr><td>128</td><td>0/200</td><td>38/200</td><td>97.57%</td></tr><tr><td>256</td><td>0/200</td><td>200/200</td><td>未観測なし</td></tr></tbody></table>
<p class="hint">中央2列は全256入力が一致した回数。右端は各試行で保留した128入力の平均。上限の拡大は結果を見た後に人が行った追試。</p>
<p class="warn">32例で上限を広げ、さらに64周しても、200回すべてで観測例に適合しながら完全復元は0回。更新手順を得ても、少数例から正しい仮説を選び出す問題が残った。</p></section>
<section><h2>5　自動化の範囲</h2>
<p>人が用意したのは、符号付きの重み、入力・AND・OR・切片を使うしきい値回路、算術式の文法、探索と採点の方法。システムはその範囲で重みを書き換える式を選んだ。失敗の判定や探索の方法まで一から作ったとはいえない。</p>
<p>正誤の1ビットは二値の予測と組み合わせれば正解が分かる。学習には教師情報がある。前回とは内部表現も変えており、復元率の差を単一の変更だけに帰すことはできない。</p></section>
<footer>Epistemic Exoskeleton　/　v0.4　更新手順の探索<br>実行コード、候補式、出力、検証方法は同じディレクトリに収録。</footer></main>
<script>
const frames=__F__,get=id=>document.getElementById(id);
function paint(){const i=Number(get('stage').value),r=frames[i];get('g').textContent=i;get('hit').textContent=r.n3;get('miss').textContent=r.loss;get('formula').textContent='w′ = '+r.program;get('point').setAttribute('cx',50+7.35*i);get('point').setAttribute('cy',217-Number(r.n3))}
get('stage').oninput=paint;paint()
</script></html>"""
tt=''.join(f'<tr><td>{r["t"]}</td><td>{int(r["query"]):02b}</td><td>{r["prediction"]}</td><td>{"失敗" if int(r["miss"]) else "正解"}</td><td><code>{r["operator"]}</code></td></tr>' for r in trace[:6])
(base/'Epistemic-Exoskeleton-v04.html').write_text(web.replace('__T__',tt).replace('__SVG__',svg).replace('__F__',json.dumps(lineage)),encoding='utf-8')
