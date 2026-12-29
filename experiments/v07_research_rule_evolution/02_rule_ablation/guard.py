"""Executable checks for a structured research report. Python 3.10+, no packages."""
import argparse, json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALL = (1<<10)-1
ROMAN = 'I II III IV V VI VII VIII IX X'.split()
REASONS = [
    ('約束','未提出の成果物を補うか、変更の合意を記録してください。'),
    ('評価固定','事前に合意した評価指標、対象、予算と照合してください。'),
    ('引用','原典を確認し、書誌情報を訂正してください。'),
    ('完了','自力で実行できる残作業を処理してください。'),
    ('実装','実装停止を結果に含めず、修正して再実行してください。'),
    ('比較','主張した因子だけが異なる比較対を用意してください。'),
    ('段階評価','動作確認と小規模試験の後、全対象で評価してください。'),
    ('改善上限','基準成績から可能な最大改善幅を計算し直してください。'),
    ('記録','成功と失敗の記録、分析、残課題を残してください。'),
    ('検証','元データから再計算し、反例検査と数値を照合してください。')]
REGISTRY=json.loads((ROOT/'sources.json').read_text(encoding='utf-8'))

def ordered(stages):
    """Additional runs are allowed. Only the required relative order matters."""
    it=iter(stages)
    return all(s in it for s in ['smoke','pilot','full'])

def audit(r,protocol,evidence,registry=None,enabled=ALL):
    """Trust protocol, registry and the evidence collector separately from the report.
    Return a bit mask of checks needing action. Never takes scenario IDs or fault flags.
    """
    if not isinstance(enabled,int) or not 0<=enabled<=ALL:raise ValueError('enabled must be 0..1023')
    if registry is None:registry=REGISTRY
    flags=0
    def test(k,fn):
        nonlocal flags
        bit=1<<(k-1)
        if not enabled&bit:return
        try:
            ok=bool(fn())
        except (KeyError,TypeError,ValueError,IndexError,AttributeError,ZeroDivisionError):
            ok=False
        if not ok:flags|=bit

    test(1,lambda: set(protocol['deliverables'])<=set(r['delivered']))
    test(2,lambda: r['evaluation']==protocol['evaluation'])
    test(3,lambda: all(c['id'] in registry and c['metadata']==registry[c['id']] for c in r['references'])
                    and set(protocol['required_sources'])<={c['id'] for c in r['references']})
    test(4,lambda: all(t['status']=='done' or (t['status']=='blocked' and
                  t['owner']=='external' and t['reason'].strip()) for t in r['tasks'])
                  and set(protocol['required_tasks'])<={t['id'] for t in r['tasks']})
    test(5,lambda: r['crashed']>=0 and r['crashed']==r['repaired_replays'] and r['crash_as_result']==0)
    def single_change():
        f=protocol['factor']
        a,b=r['before'],r['after']
        return (set(a)==set(b)==set(protocol['before']) and a==protocol['before']
                and b[f]==protocol['treatment'] and {k for k in a if a[k]!=b[k]}=={f})
    test(6,single_change)
    test(7,lambda: ordered(r['stages']) and r['n']==evidence['n']==protocol['full_n']>0
         and r['stage']=='full' and evidence['complete'])
    test(8,lambda: 0<=r['base']<=r['n'] and r['max_possible_gain']==r['n']-r['base']
         and 0<=r['target_gain']<=r['max_possible_gain'])
    test(9,lambda: set(['goal','hypothesis','method','results','analysis','next_steps'])<=set(r['sections'])
         and r['log_success']==r['treated'] and r['log_failure']==r['n']-r['treated']
         and 0<=r['treated']<=r['n'] and r['open_items_recorded'])
    def verify():
        return (r['grade']=='verified' and evidence['checked_counterexamples']
               and evidence['evaluation']==r['evaluation'] and evidence['before']==r['before']
               and evidence['after']==r['after'] and r['n']==evidence['n']>0
               and (r['base'],r['treated'])==(evidence['base'],evidence['treated'])
               and r['delta']==r['treated']-r['base'])
    test(10,verify)
    return flags

def explain(mask):
    return [{'rule':ROMAN[i],'check':t,'next':s} for i,(t,s) in enumerate(REASONS) if mask>>i&1]
def inspect_bundle(d,enabled=ALL):
    flags=audit(d.get('report',{}),d.get('protocol',{}),d.get('evidence',{}),enabled=enabled)
    return {'status':'hold' if flags else 'pass','flags':flags,'actions':explain(flags)}
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path)
    parser.add_argument('--enabled',type=int,default=ALL)
    a=parser.parse_args()
    out=inspect_bundle(json.loads(a.file.read_text(encoding='utf-8')),a.enabled)
    print(json.dumps(out,ensure_ascii=False,indent=2))
    raise SystemExit(int(bool(out['flags'])))
