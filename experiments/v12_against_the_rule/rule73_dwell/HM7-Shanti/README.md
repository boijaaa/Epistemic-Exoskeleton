# HM7-Shanti

> [再現用ZIP](../HM7-Shanti.zip) を別のディレクトリに展開してから検査してください。大きなデータはZIPに収録しています。全7件の[横断検査](../README.md#検算)も利用できます。

HM7-Shanti.md が本文。Python 3.12 と NumPy 2.3.5、リトルエンディアンの Linux で検査。Python の -O、C++ の -DNDEBUG は使わないでください。

## 検算

- python3 prove.py で有限列挙と予測限界を検算（標準ライブラリのみ）。hm7.py に前回の壁の定義と補助関数を収録。
- python3 check.py で上記の検査と、同梱する2時点の実際の右半分 snapshots.bin、全823,543標本の幅10の語 suffixes.bin から比較表、反転結果を再計算。
- python3 local_check.py で文字列を用いた更新と照合（343段後まで）。
- 黒1マスからやり直す場合は先に以下を実行。bin と csv は再生成時に上書きされます。

```sh
g++ -O3 -std=c++17 -march=native replay.cpp -o replay
./replay
python3 check.py
python3 local_check.py
```

## 表

- dictionary.csv は幅7の12種類から現在〜49段後の y を予測。先頭0を保持するためビット列を文字列として読む。
- minimal.csv は幅ごとの最初の予測不能時刻と実際の反例。m1、m2 は標本番号。
- bounds7.csv、bounds10.csv は観測条件ごとの幅7の不一致数の上下界。状態を広く許したグラフから計算したため、全ての候補が実際に出ると仮定しない。
- graph18.csv は幅18の状態と遷移。pairs.csv は同方向の343段差の2,156組。
- windows.csv は毎段の7マスの文字列。A、Bが実際の軌道、flipは1点反転、fiveは連続5点を入れ替えた仮想実験。
- growth.csv は各背景に対する1点反転の差の数。natural_in_cone は元の2区間を位置合わせし、同じ範囲で比較した数。元から存在した他の差も含む。

反転実験は起点から左右 2×16,807+32 マスの元データを確保し、経過 h で左右 h マスにある差を測る。必要な初期半径は最大 2h。観測端の外が影響しない。反転なしの2列は7段ごとに幅10で黒1マスからの記録と一致することも検査する。
