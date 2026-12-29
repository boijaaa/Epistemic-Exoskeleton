# Research Rule Evolution — When Should an AI Abandon Its Own Rules?

**研究規則の進化 ― AIはいつ自らの規則を手放すべきか**

昨日まで誤りの手掛かりだった「予定と実際の問数が違う」という情報は、集計時に問数が自動で修正されるようになっても役立つだろうか。自動修正が止まったら、もう一度その情報を使えるだろうか。

この問いを切り分けるため、追試では**同じ512件の模擬報告を、同じ順序で3周**させた。学習器に見える24列は変えず、2周目だけ集計を自動で修正した。学習器は64件ごとに判定し、その後に各報告の成否を受け取る。工程の変化は知らせない。

| 各周の終了時点 | 1周目 | 2周目 | 3周目 |
|---|---|---|---|
| 2周目だけ自動修正 | 2条件を使用 | 全条件を停止 | 最初と同じ2条件を使用 |
| 自動修正なし | 2条件を使用 | 2条件を使用 | 2条件を使用 |

この変化は**24反復すべて**で起きた。履歴は保存したまま、予測に使う条件を選び直した。工程の変化に先回りしたわけではない。例えば、自動修正が始まった直後の64件ではまだ以前の条件を使い、その成否を受け取ってから停止した。

[各反復で選ばれた式](03_rule_evolution/results/identical.csv) · [ラウンド別の誤り](03_rule_evolution/results/identical_rounds.csv) · [追試の設計](03_rule_evolution/EXTRA.md)

## 3つの実験

[Epistemic Exoskeleton v0.3](../v03_pattern_stock/) の反例探索を起点に、探索の規則を選び、その探索結果を報告する際の検査を設計し、最後に検査そのものを学習の対象にした。第1実験の[先読み追試の観測記録](01_rule_acquisition/results/foresight.csv.gz) 20,603行を第2・第3実験で共用した。

### 01　[Rule Acquisition ― 3回失敗したら方向を変えるか](01_rule_acquisition/)

同じ方向で反例を3回続けて発見できなかったとき、次の質問で逆方向を試す。3変数の主試験16,764件では、6問以内の発見率が自由に方向を選ぶ方式の95.93%から、上限を設けた方式の96.25%に上がった。

探索的追試では、連続失敗数に応じた243通りの方策から、6問以内の発見数などを使って選抜した。選ばれた方策は上限3回と同じ動作になった。ただし、別の3変数15,402件で上限を加えた効果は、1問先読みで **+0.66ポイント**、2問先読みで **−0.14ポイント** だった。4変数の追試ではいずれも発見率が下がった。

[主試験](01_rule_acquisition/results/paired.csv) · [選抜した方策](01_rule_acquisition/results/discovered.json) · [先読み別の比較](01_rule_acquisition/results/foresight_pairs.csv)

### 02　[Rule Ablation ― 十戒のどの検査が誤りを止めるか](02_rule_ablation/)

研究者向けの十戒を、構造化された報告に適用できる10個の検査に翻訳した。64件の基準報告に不備を組み合わせた65,536件を、検査の有効・無効を変えた全1,024構成で調べた。数値の誤りをすべて止めた最小構成は第II・VI・VII・X戒の4項目だった。これでも数値が合っていて手続きに不備のある1,984件は通過した。

追加試験では、報告側と検算側が同じ2列を取り違えると、10項目すべてを有効にしても数値が変わった54件をすべて見逃した。元の比較条件に戻って観測を読み直すと、54件すべてを検出できた。

[全構成](02_rule_ablation/results/configurations.csv) · [同じ列を取り違えた64件](02_rule_ablation/results/shared_source.csv) · [独立した再集計](02_rule_ablation/independent.py)

### 03　[Rule Evolution ― 工程が変わるときに検査を選び直すか](03_rule_evolution/)

主試験では、最初の工程で問数や先読みの深さにずれが生じる。中間の工程でそれらを自動修正する代わりに、行の欠落や最後の質問の集計漏れが起きるようにした。最後に初めの工程に戻した。冒頭の同一入力の追試とは別の実験である。

各方式に同じ36,864件の模擬報告を順に与えた。24反復、各24ラウンド、各64件で、すべての予測は当該ラウンドの正解を知る前に行った。

| 規則の扱い | 正しい報告への誤警告 | 数値の誤りの見逃し | 合計 | 誤判定率 |
|---|---:|---:|---:|---:|
| 過去の条件を残して追加 | 7,281 | 1,174 | 8,455 | 22.94% |
| 履歴を区間に分けて選び直す | 3,544 | 2,044 | 5,588 | 15.16% |

**見逃しをどれだけ重く見るかで判断が変わる。** 選び直すと誤警告が3,737件減り、見逃しが870件増えた。誤警告1件の費用を1とすると、見逃し1件の費用が 3,737 ÷ 870 ≈ 4.30 を超える場合は、条件を追加していく方式のほうが総費用は小さい。これは保存した予測を別の重みで採点した結果で、重みに合わせた再学習は行っていない。

[全方式の比較](03_rule_evolution/results/totals.csv) · [規則の推移](03_rule_evolution/results/cycle.csv) · [費用別の比較](03_rule_evolution/results/costs.csv) · [学習器](03_rule_evolution/learner.py)

## 結果を読むときの注意

- 24反復の結果は、設計した学習器による合成課題の成績である。人が比較演算、入力列、目的関数、規則の選択方法を用意した。「手放す」は現時点の予測に使わなくなることを指す。
- 実在の論文における誤りの頻度、原典の著者や機関の研究成績、言語モデル全般の能力を測ったものではない。別に行った[AIエージェントの試行](03_rule_evolution/#aiエージェントの試行) は同じ基盤モデルで各1系列。保存した提出プログラムを再生できる。
- 主試験と結果を見て設計した追試を分けて記録した。各計画のハッシュはファイルの同一性を検査するためのもので、外部の事前登録や時刻認証は行っていない。

## 再現手順

リポジトリのルートから実行する。保存ファイルのハッシュ、3実験間のデータ一致、主な件数と各反復での式の再採用は Python 3.12 の標準ライブラリで確認できる。

```sh
python experiments/v07_research_rule_evolution/reproduce.py
```

再生成まで行うには以下を実行する。Python 3.12.16、NumPy 2.3.5、scikit-learn 1.8.0 で確認した。各実験の計算と検算を一時フォルダーで実行し、HTMLと圧縮データを含む保存ファイルと照合する。実験に外部モデルの呼び出しやAPIキーは不要。圧縮ライブラリや改行の違いはバイト単位での照合に影響する。

```sh
python -m pip install -r experiments/v07_research_rule_evolution/01_rule_acquisition/requirements.txt
python experiments/v07_research_rule_evolution/reproduce.py --full
```

各レポートはダウンロードしてブラウザーで開くと、条件を変えて比較できる。

- [Switching-After-Three.html](01_rule_acquisition/Switching-After-Three.html)
- [AI-Researcher-Ten-Rules.html](02_rule_ablation/AI-Researcher-Ten-Rules.html)
- [Research-Rule-Learning.html](03_rule_evolution/Research-Rule-Learning.html)

## 参考資料

- Zimmer ほか、[The Agentic Researcher](https://arxiv.org/abs/2603.15914) の [研究手順](https://github.com/ZIB-IOL/The-Agentic-Researcher/blob/main/INSTRUCTIONS.md) を参照した。3回失敗後の切り替えは十戒に続く運用指示で、第1実験で扱った。第2実験の10検査は原文をこの課題向けに定義したもの。参照したファイルの Git blob は `691fa74d5580053ce6195da1325698e151d481a4`。
- Siepe ほか、[ADEMP-PreReg](https://github.com/bsiepe/ADEMP-PreReg) と [関連論文](https://doi.org/10.1037/met0000695) をシミュレーションの目的、データ生成、評価指標などの整理に用いた。
