# Aion–Kairos × Epistemic Exoskeleton | 符号多項式と等冪和

Python 3.10 以上、標準ライブラリのみ。展開先で以下を実行してください。

    python -B experiment.py
    python -B check.py

実行環境は Python 3.12.16。最初のコマンドで results 内の JSON と CSV を再生成します。後者は探索コードに依存せず、部分集合による展開、二つの論理式、組分けと和、反復除算による重複度分布、主要な履歴項目を確認します。report.html は実行時点の固定レポートです。外部通信、API キー、追加インストールは不要です。

## 課題

polynomial.txt は各行左から順に 16 項、上から 16 行、定数項を先頭に並べた既知の符号列です。実験者が + から始めて符号反転した複製を末尾につなぐ操作を 8 回行って作りました。この規則は探索関数に渡しません。既知の等冪和構成の再発見テストです。未解決問題の証明を主張しません。

指数 n=i+16j の係数を c[n] とします。最初に i=0 または j=0 の 31 個を公開します。予測に使う 8 入力は順に c[i] の負号、c[16j] の負号、i の下位 3 ビット、j の下位 3 ビットです。各組のビットは下位から並べます。この符号列では 256 行が相異なります。分割法と特徴量は実験者が指定しました。正負の合成規則と因数は入力していません。

## 利用したソース

GitHub の下記のファイルを無変更で同梱。mono.py のみファイル名を変えています。experiment.py は読み込み前に Git blob ID を照合します。改行は LF のまま保持してください。

- [Aion-Kairos bits.py](https://github.com/boijaaa/Aion-Kairos/blob/6c34758f5102cf9b5257c1fe8448e120f89b98a3/v0.6/questions/bits.py) の choose・balance・keep。元の回路用の質問と予測表 Q, M を係数と論理式の表に差し替え、双方の全質問を許可し、同点規則と交互の担当を維持。
- [Epistemic-Exoskeleton v0.2 run.py](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/777c630e9a728997f626d89e2570d5f7f983c3fa/experiments/v02_monotonicity/run.py) の score。既知の観測と矛盾する可能性がある比較の数を最大化。
- [Epistemic-Exoskeleton v0.3 engine.py](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/777c630e9a728997f626d89e2570d5f7f983c3fa/experiments/v03_operator_synthesis/engine.py) の search, Index.consistent, failures, induce。AND/OR から開始し、候補が空のときだけ演算を追加して同じ観測を再適用。候補は木構造で最大 4 ゲート、同じ 256 行の出力は一候補にまとめます。

## 各条件

全条件で候補表は共通です。ascending は指数順、balance は候補の二分優先、audit_frozen は反例探索後も演算固定、audit_ascending は反例探索と演算追加後に指数順、audit_balance はその後に二分優先。random は未観測 225 点を seed 0〜499 で並べ替えました。どの条件でも質問数は候補を一本に絞るまでの追加分で、検証の読み取りは含みません。検証は全 256 点で実行し、一つでも違えば失敗です。候補がない場合も失敗です。遅延条件のみ指定の質問数の後に必ず再点検します。255 番だけ変えた対照は誤った候補を検証で棄却できるかを測ります。

推定された列から 2 入力の出力表を読んで、他の 6 入力に依存しないか、符号の積に対応するかを検査します。これは人が用意した変換条件です。通った場合に限り 16×16、4×4、2×2 の各分割で同じ積の規則を検査し、葉の 2 係数を因子とします。展開は整数演算です。一般の代数系、Lean 証明器、汎用の因数分解器を使った実験ではありません。

## 出力

- results/record.json に全条件の主要履歴、遅延 0〜6、対照、因子、重複度分布を記録。negative=1 が負、row は特徴量の整数、votes_negative は負と予測した候補数、left は残存数。refit は演算拡張後の残存数です。
- results/random.csv はランダム順の各試行。results/groups.csv は正負の組。results/powers.csv は各累乗和と差。0 乗は要素数とします。
- 追加の一意性検査では、定数項 +1 の長さ 16 の全符号列について x=1 の重複度を計数します。A(x)B(x^16) の形に限れば重複度が足し算になるため、この分布から直ちに最大値と達成組数が分かります。任意の二分割に対する一意性は含意しません。
