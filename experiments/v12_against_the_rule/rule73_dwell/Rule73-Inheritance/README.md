# 規則73の再形成の検査

> [再現用ZIP](../Rule73-Inheritance.zip) を別のディレクトリに展開してから検査してください。大きなデータはZIPに収録しています。全7件の[横断検査](../README.md#検算)も利用できます。

本文は Rule73-Inheritance.md。計算には Bash、Python 3.10以上、NumPy 1.24以上、C++17、OpenMP対応の g++ を使う。WindowsではWSLなどのリトルエンディアン環境を想定した。Pythonの assert を有効にする。

## 記録からの検算

```sh
bash check.sh
```

一時ディレクトリで実行する。収録した550万標本を入力に、分岐の全比較、重ならない証拠、幅64の接続、短い周期、幅10のグラフ、72文字の列挙と局所更新を検査する。最後の行が All requested checks passed. なら終了。候補集合と収録済み結果の照合、小さい幅の全検査を含む。大規模な閉路探索をやり直すコマンドは下記に分けた。

- words.bin は1標本1バイト。下位ビットが壁に最も近いセル。一つのバイトを7桁の二進数で表示すれば $W_7$ になる。
- suffix.cpp は全接尾辞を辞書順に並べ、同じ語の次が0と1に分かれる境界を見る。キー先頭64ビットが同値なら残りも比較する。同じ接頭語の集合は連続し、0側と1側の境界の隣接対を調べれば最長値を落とさない。maxima.txt の各行は使用する標本の下限、続いてA、Bの順に一致長、0側開始、1側開始。
- independent.py は254文字の全窓を可逆な32バイトに詰め、同じ語の全対を比較する。matches.csv には両側に延ばせない組を記録。末尾に達して次の色がない組は数えない。
- schedule.py は matches.csv から、型を保って元の2例の後でどこまで伸ばせるかを検査する。signature.py は未排除の周期列に現れない語を探し、実測回数と照合する。
- inherit.py は元の254文字を固定する。relay.csv の cut はその段階で使える最初の標本、exclusive_end は分岐の直後の標本番号。bridge.py は cuts.txt の6行の幅1,088を使い、接続点と出力を再検査する。
- structure.py、periodic.py、memory.py は本文の短い語の定理を検査する。周期の枚挙は循環移動を除く。periodic.txt の各周期行には最小周期、候補数、排除時の最大幅、未排除語を記録した。幅110または5,000状態で止まった未排除語を含む。周期5の特別な検査では幅82まで別の上限を用いた。

## 初期状態からの再計算

次はコードと同じディレクトリから行う。別ディレクトリを作るので収録した words.bin は書き換わらない。実行には数分以上かかる。

```sh
mkdir -p replay
g++ -O3 -std=c++17 -march=native -fopenmp clock.cpp -o replay/clock
(cd replay && OMP_NUM_THREADS=8 ./clock 5500000)
cmp replay/words.bin words.bin
g++ -O3 -std=c++17 -march=native scan.cpp -o replay/scan
(cd replay && ./scan)
python3 bridge.py replay/wall.bin
```

clock.cpp は時刻283から、リポジトリの[時計と規則73との対応](https://github.com/boijaaa/Epistemic-Exoskeleton/tree/main/experiments/v12_against_the_rule/clocks)を利用。時計 $i$ は偶数位置 $2i$ が白のとき鳴る。奇数位置 $2i+1$ の色は直前に両隣の時計がともに鳴っていれば黒になる。時計が鳴った時、隣が片方だけ同時に鳴れば次は3段後、それ以外なら2段後。時計の更新は半径1なので、1,344段をまとめて進める際、隣の区画から左右それぞれ23個の64ビット語を含めてから中央を残す。外側には既存の long_run.cpp と同じ周期3の背景を用いる。clock-cuts.txt は公開結果のうち対象範囲の標本番号と64個の時計の16進表記。

scan.cpp は初めの1,323,886標本を規則73のセルそのものから計算し、幅1,088を保存する。出力は約180 MB。対称性で負の座標を折り返し、因果範囲の外は全白と全黒を交互に置く。

## 閉路探索の再計算

```sh
bash check.sh full
bash check.sh extra
```

full は壁72回の主検査と36回での再検査を含む。extra はさらに76、80、84、88回の表を再計算する。いずれも長時間を要する。OMP_NUM_THREADS で並列数を調整できる。出力各行は位相語、検査終了幅、残った位相付き頂点数の最大値。**幅が負なら絶対値の幅で打ち切り**。正の幅はその幅で経路が空になったことを示す。

- classes.py と periodic.py が周期候補を生成。初回は lifts.cpp を使い、20万頂点を上限とした。72.out の打ち切り3件は hard72.out で再検査した。fast.out は疎な到達集合を使う sparse.cpp で同じ3件を検査し直した結果。上限を変えたため、打ち切り幅が異なる。word36.out は残った18文字を2回並べた場合。
- audit72.py は別の二進列挙と短い直接計算による検査。lifts.cpp と sparse.cpp は幅を拡張する部分が共通である。両実装を照合しただけでは検出できない誤りに備え、16入力を文字列として7段進める全検査と、小さい幅で窓を直接列挙する比較を加えた。
- extra.out は76、80、84、88の初回打ち切り分に75万頂点の上限を使った再検査。other.py は各周期で全候補を網羅することを確認して集計する。other.txt の last excluded width は排除できた語の中での最大幅である。

さらに上限を上げた2本の検査は、次のコマンドで実行できる。どちらも上限に達し、未排除の候補数は変わらなかった。deep.out の検査はこの実行環境で約10分を要した。

```sh
g++ -O3 -std=c++17 -march=native -fopenmp sparse.cpp -o sparse
head -n 1 hard72.out | cut -d' ' -f1 | OMP_NUM_THREADS=1 ./sparse 8500000 3000 | cmp - deep.out
awk 'length($1)==76 && $2<0 {print $1}' extra.out | OMP_NUM_THREADS=3 ./sparse 1800000 3000 | cmp - more76.out
```

元の504段候補の検査は hard72.out の未決1件を深めた。幅706で8,520,636頂点が残り、設定した850万頂点の上限を超えた。頂点数は位相を区別した窓の数であり、可能な軌道の数ではない。
