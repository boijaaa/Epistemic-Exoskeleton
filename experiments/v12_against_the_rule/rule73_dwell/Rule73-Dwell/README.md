# Rule73-Dwell

> [再現用ZIP](../Rule73-Dwell.zip) を別のディレクトリに展開してから検査してください。大きなデータはZIPに収録しています。全7件の[横断検査](../README.md#検算)も利用できます。

主文は Rule73-Dwell.md。周期候補の「残る」は未排除を意味する。Linux、Bash、Python 3.10以上、NumPy、C++17とOpenMPに対応した g++ を使用。Python の -O や C++ の -DNDEBUG で検査を無効にしないこと。

## 検算

```sh
bash check.sh
bash check.sh full
```

引数なしでは収録データから滞在時間、有限グラフの増減規則、隠れた間隔の検査、保存した候補表の網羅性と集計を確認する。full はさらに、周期候補を排除する全ての主要計算をやり直す。収録時に full を実行した結果は full-check.txt。検算は一時コピー上で行う。並列数を下げる場合は OMP_NUM_THREADS を設定する。

黒1マスから観測データを作り直すには次を実行する。数分以上かかる。元の words.bin を上書きしない。

```sh
mkdir -p replay
g++ -std=c++17 -O3 -march=native -fopenmp clock.cpp -o replay/clock
(cd replay && OMP_NUM_THREADS=8 ./clock 5500000)
cmp replay/words.bin words.bin
```

words.bin は前回の Rule73-Inheritance.zip に収録した550万標本。時刻 $7m+3$、壁の直前7マスを1バイトで持ち、最下位が観測する色。clock.cpp は[リポジトリの時計列](https://github.com/boijaaa/Epistemic-Exoskeleton/tree/main/experiments/v12_against_the_rule/clocks)を使う。最初をセルで更新した後は、偶数位置の白を時計の発火とし、隣が片方だけ同時に発火すれば3段後、他は2段後に再発火する。奇数位置が黒になる条件は直前に両隣が発火したこと。今回はこの保存データを読み直して新たな分析を行った。

## データ

- cycles.csv に19万8,070周を収録。cycle は周番号。start_m と end_m は始まりと次の5の標本番号。start_step は始まりの実時刻。A、B、C は1・2・4の滞在回数、dA、dB、dC は次の周から今の周を引いた値。最後の行は次の周が未完のため増減を空欄にした。
- transitions.csv は補正列の遷移件数。lag=1 は隣の値。lag=3 は同じ成分の次の周。signs.csv は周ごとの増減の向きの件数。forks.csv は10周連続の一致後に分岐する全4組。results.txt は集計の出力。
- periods.csv は固定と交互の未排除候補。T_1 と T_2 は各3桁で1周。canonical_r は循環移動を除いた補正列の最小周期語。min_y_period はこの候補が実現した場合の壁の色の最小周期。

## 証明のコード

- Rule73-Cycle.py は幅22での区切り規則、dwell.py は復号と実測、stay_extended.py と stay.cpp は幅22、32、46での語と差の検査を担当する。
- tails.cpp は前後のつながりを検査し、strong.cpp は強連結成分を使う。出力各行は補正列の語、検査終了幅、検査中の頂点数の最大値。幅が正ならそこで空、負ならその絶対値の幅で打ち切った。各段階の頂点数・幅の打ち切り値は check.sh に記載した。r1.txt から r6.txt はまず補正列の長さ1〜6の周期について調べた結果。focus.out、deeper.out は長さ1、3の残存分、deeper2.out は長さ2、6の残存分を再検査した結果。summary.txt は集計結果。
- flag.py は 51 を含む周期候補を列挙し、base51.out と end51.out に2段階の検査を収録した。summarize.py は集計と独立の候補列挙を行う。
- hidden5.cpp と direct.cpp は条件付きの幅122の検査。前者は2マスずつ追加、後者は128ビット整数で窓の全体を直接計算する。強連結成分の処理は共通。両者とも hidden5.txt と一致することを確認する。
