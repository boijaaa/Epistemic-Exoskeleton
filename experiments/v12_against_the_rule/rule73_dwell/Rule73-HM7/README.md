# Rule73 — HM/ATLAS と7進数

> [再現用ZIP](../Rule73-HM7.zip) を別のディレクトリに展開してから検査してください。大きなデータはZIPに収録しています。全7件の[横断検査](../README.md#検算)も利用できます。

図と証明の説明は Rule73-HM7.html を開いてください。GitHub上の既存コードに依存せず再計算できます。有限列挙の数学的な前提は、既存の [wall73.lean](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v12_against_the_rule/wall73.lean) の wall_has、W_big、odd_cells です。ここで追加した命題は Lean 未形式化です。

## 1. 有限列挙だけを検算する

Python 3 の標準ライブラリで動きます。検査のため assert を有効にしてください。

```sh
python3 proof.py
```

graph.csv は36状態の遷移を、補った3マスごとに列挙しています。同じ行き先をまとめると61辺です。列はビット列なので、表計算ソフトで開く場合は文字列扱いにしてください。

## 2. 同梱した観測値から再集計する

Python 3.12、NumPy 2.3.5 で検査しました。生成表と図入りの報告を上書きします。

```sh
python3 analyze.py
python3 report.py
```

observations.npz の C は中心から右2マスの色を np.packbits の標準順で保存したものです。実データ長は 7^8。E[m,r] のビット6が壁のすぐ内側、ビット0が7マス目。時刻 7m+3+r の位置 4m−4+u[r]−d の色をビット 7−d に収めています。u = (0,1,1,1,2,3,3)。最後の m は位相0のみ集計し、残る位相は全位相の集計から除きます。

## 3. 原点だけ黒の状態から再生成する

C++17 と Python、NumPy が必要です。約139 MBの作業用バイナリを生成します。配布物には含めていません。コンパイラの -DNDEBUG と Python の -O は使わないでください。

```sh
g++ -O3 -march=native -std=c++17 orbit.cpp -o orbit
./orbit
g++ -O3 -march=native -std=c++17 clocks.cpp -o clocks
./clocks
python3 analyze.py orbit.bin
python3 report.py
```

orbit.cpp は対称な右半分を計算します。未到達領域は白と黒が交互に切り替わります。各時刻について0、4⌊t/7⌋−80、4⌊t/7⌋−16から始まる64マスずつを記録します。負の開始位置は窓全体を0で埋めておき、分析時に初期の必要な値を中心の窓から鏡映します。clocks.cpp は偶数位置の発火と待ち時間を使って各保存窓を再計算して照合します。バイナリ生成と読み込みは同じバイト順の環境で実行してください。

## 結果表

- scales.csv は壁側 y（7段に1回）と中心側 C（毎段）の2区間の比較です。starts_tested は比較できる開始位置の総数。longest は連続一致の最大標本数、first_longest はその最初の標本番号、min_mismatch は区間あたりの最少不一致数です。matching_starts は完全一致の開始位置数、runs はその連続区間数、aligned は開始標本番号が samples の倍数の一致数です。1標本ずらした重複も含みます。
- widths.csv は343段について内側1〜7マスの幅を変えて比べます。all_phases では7段の一組を1標本として、どこか1点でも異なれば不一致と数えます。
- witness.csv は幅6、位相0で49標本が繰り返す唯一の開始位置の記録です。ビット列は左から右へ座標の昇順です。
- kernel.csv は f(7^k n + r) の n=1…48 の値を余りごとに比較したものです。cumulative は同じ系列内で深さ0からの重複を除いた列数です。
- controls.csv は目標間隔とその前後2標本で、比較数をそろえた一致率・相関です。y の1標本は7段です。時系列の重複があるため独立試行としては扱えません。

今回の結果だけで無限の自己相似性や足す型の有無は判定できません。
