"""Render the two exhaustive comparisons to a standalone report."""
from pathlib import Path
import csv,json
root=Path(__file__).resolve().parent
def read(n):
    with (root/'results'/(n+'.csv')).open(encoding='utf-8') as f:return list(csv.DictReader(f))
def fill(n):
    rows=read(n)
    assert [int(r['active']) for r in rows]==list(range(1024))
    return [[int(r[k]) for k in ['reports','numerical_error','reversed','defective']] for r in rows]
rules=[
('I','約束を守る','約束した成果物が提出一覧にそろう'),
('II','評価を固定する','指標・対象・質問予算が計画と一致する'),
('III','引用を確認する','書誌が事前に確認した台帳と一致する'),
('IV','実行できる作業を終える','未処理は理由のある外部判断待ちに限る'),
('V','実装を直してから判定する','停止した試行は直して再実行する'),
('VI','比較する因子を分ける','効果を測る対で変わった因子は1つ'),
('VII','段階を踏んで評価する','動作確認・小規模試験・全件評価の順を守る'),
('VIII','改善幅を見積もる','目標が現在の未成功件数を超えない'),
('IX','失敗も記録する','成功・失敗の計数と記録欄をそろえる'),
('X','主張の根拠を検算する','再集計と成功件数・差が一致する')]
inputs=''.join(f'<label class="item"><input type="checkbox" value="{1<<i}" {"checked" if 610>>i&1 else ""}><span><b>{z}　{title}</b><small>{desc}</small></span></label>' for i,(z,title,desc) in enumerate(rules))
ab=''.join('<tr><td>'+r['remove']+'　'+label[1]+'</td><td>'+r['defective']+'</td><td>'+r['numerical_error']+'</td><td>'+r['reversed']+'</td></tr>' for r,label in zip(read('ablation'),rules))
result=(root/'page.html').read_text(encoding='utf8').replace('@@CHECKS@@',inputs).replace('@@ROWS@@',ab)
result=result.replace('@@DATA@@',json.dumps([fill('configurations'),fill('locked_configurations')],separators=(',',':')))
(root/'AI-Researcher-Ten-Rules.html').write_text(result,encoding='utf-8')
