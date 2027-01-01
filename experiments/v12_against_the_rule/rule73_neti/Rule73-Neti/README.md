# 規則73の再帰を検証する

報告書は `Rule73-Neti.md`。表記の 0, 1, 2 は偶数マスの時計を表す。文字列は原点から右へ並べた。Python 3.10以降、GCC の C++17、リトルエンディアンの環境を想定する。検査には assert を用いるため、Python の -O や C++ の -DNDEBUG は使わない。

## 短い証明を確認する

このフォルダで次を実行する。Python 標準ライブラリのみで動作する。

```sh
python3 verify.py
python3 check.py
python3 proof.py
python3 certificate.py
```

- `verify.py` は3時計の表、6段前と12段前の絞り込み、矢印の対応、4段前の偶奇条件、幅75の先頭追加の不可能性、3候補、任意の回数に対する構成を検査する。
- `check.py` は同梱の短いセル記録と2段更新を照合する。`proof.py` と `certificate.py` は幅の連続増加に関する補足。
- `prepare.py` と `celltest.py` は3段前の条件の小さい例を列挙する。

## 黒1マスから4例を独立に確かめる

```sh
g++ -O3 -march=native -std=c++17 direct.cpp -o direct
./direct
```

時計による高速化を使わず、原点から右の実際のセルを更新する。別の記録 `strips.csv` は同様に `exact.cpp` で再生成できる。

## 追加の全列挙

```sh
python3 parity.py
g++ -O3 -std=c++17 deep.cpp -o deep
./deep 7
g++ -O3 -std=c++17 family.cpp -o family
./family 8
```

引数は2段更新の回数。`deep.cpp` は左右を自由にした矢印列の過去を検査する。`family.cpp` は原点の鏡映を課し、指定の3候補の過去と、反復を読み終えた境界状態の集合が固定することを検査する。大きな引数では計算量が急増する。`fortyfour.py` は同じ無限系列について、周期列と末端2通りの直接構成によりさらに深い過去を証明する。

## 1,200万段を再計算する

NumPy と OpenMP を使う。約96 MBの `center.bin` は再生成できるため同梱していない。下の実行では `center.bin` と `high.csv` を作り直す。各スクリプト名と同名のログに実行結果を収録した。

```sh
g++ -O3 -march=native -std=c++17 -fopenmp clocks.cpp -o clocks
OMP_NUM_THREADS=4 ./clocks 12000000
python3 replay.py
python3 realchain.py
python3 witness.py
```

`high.csv` は幅67以上の18例。`replay.py` は全時刻の時計更新の内側と、独立なセル記録の一致を調べる。`witness.py` は幅を48減らす操作後の先頭が以前の実軌道とどこまで一致するかを比較する。有限の一致は後続全体の一致を意味しない。

## 衝突を元のセルから追う

`center_particles.py` は黒1マスから10万段の衝突を数え、右側で最初に色が変わる位置を追う。実行時に `central_collisions.csv` を生成する。`fork.py` は最初の10回の衝突が一致し、11回目に分かれる2区間を調べる。[比較表](center_fork.csv) の位置は原点を0とする。`returning.py` は離れた位置で同じ形が拡大して再び現れる例と、同じ時間差での反復が止まる例を照合する。`realcase.py` は本文第3節の24周期が破れる例を確かめる。

```sh
python3 center_particles.py
python3 fork.py
python3 returning.py
python3 realcase.py
```
