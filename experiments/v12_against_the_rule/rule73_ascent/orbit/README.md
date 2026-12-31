# 実際の軌道の再現方法

Linux のリトルエンディアン環境で Python 3.10 以上、NumPy、g++（C++17、OpenMP）を使用。各コマンドは orbit フォルダー内で実行する。検査に assert を使うため、Python の -O と C++ の -DNDEBUG は使わない。下記のコマンドは GCC の汎用オプションである。計測時は x86 でさらに -mprefer-vector-width=512 を指定した。環境に応じてスレッド数を変更してよい。

## 中心

```sh
export OMP_NUM_THREADS=6
g++ -O3 -march=native -fopenmp -std=c++17 run.cpp -o run
python sanity.py | diff -u sanity.txt -
./run 56000000 long.bin
sha256sum -c long.sha256
python audit.py long.bin | diff -u orbit.txt -
g++ -O3 -march=native -fopenmp -std=c++17 cells.cpp -o cells
./cells 15757900 long.bin | diff -u direct.txt -
```

run.cpp は時刻0〜N+1の時計0〜63の発火を64ビットずつ保存する。long.bin は 448,000,016 バイト。時計の発火の漸化式を使い、中心は左側を鏡映し、遠方は影響が届くまでは一様な背景とする。2段で高々1時計しか発火の影響は伝わらないため、後半は出力に必要な範囲だけに絞る。512段ずつ進める際に各作業領域には両側に余白を付けている。周期境界は使っていない。

sanity.py はブロック境界の前後を含む5種類の最終段で、元の規則73を整数ビット列で更新した結果と比較する。audit.py は奇数段を全て読み、連続の回数と最初の不一致による予測を照合する。exact/theorem.py の表を使う。orbit.txt の at_least 行は組数、該当数、初出時刻、初出時の36文字。exact 行は語、一致文字数、次の文字、k、該当数、初出時刻。発火間隔を完了した例のみ k の実測に含める。

cells.cpp は元のセルだけを直接更新し、各時刻の x=0,2,…,62 の白マスと記録済みの発火ビットを比較する。本実験では3,000万段の出力を用いて照合し、5,600万段の出力と先頭 240,000,016 バイトの完全一致を確認した。ここでは後者のファイルを直接使えばよい。

## 中心から右側の全開始位置

```sh
export OMP_NUM_THREADS=7
g++ -O3 -march=native -fopenmp -std=c++17 anywhere.cpp -o anywhere
g++ -O3 -march=native -std=c++17 direct_scan.cpp -o direct_scan
./anywhere 600000 | diff -u direct_scan.txt -
./direct_scan 600000 | diff -u direct_scan.txt -
./anywhere 16000000 | diff -u scan.txt -
g++ -O3 -march=native -fopenmp -std=c++17 witness.cpp -o witness
./witness | diff -u witness.txt -
```

anywhere.cpp は時刻 t の [0,t] を調べる。両端を含める。各始点から12マス間隔が右にちょうど k 回連続する場合を k≥4 に限って集計した。7個の黒が並んだら、先頭からは6間隔、2個目からは5間隔、3個目からは4間隔としてそれぞれ数える。行は間隔数、開始点数、最初の時刻、同じ時刻で最も左の開始座標を示す。

時計では「黒、白5個、黒」が6時計の間隔に対応する。奇数マスの黒は両隣が黒のときしか出ないので、中の11マスは白である。始点が奇数マスの黒なら右隣も黒になり、条件を満たせない。64ビットの境界をまたぐ一致も調べ、4間隔以上の候補では時計を直接たどって長さを決める。

direct_scan.cpp は照合用に元のセルを直接更新して11個の白も全て確認する。開発時に最外周が次の64ビット領域へ進む際の1マスを落とす不具合を検出した。最外周の次の領域も丸ごと更新するよう修正し、60万段まで全開始点の件数と初出が一致した。witness.cpp は、別の分割法で元のセルを直接更新して、7個の黒の最初の例を検算する。
