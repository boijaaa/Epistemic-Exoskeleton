# Rule73-Powers

> [再現用ZIP](../Rule73-Powers.zip) を別のディレクトリに展開してから検査してください。大きなデータはZIPに収録しています。全7件の[横断検査](../README.md#検算)も利用できます。

説明は Rule73-Powers.md にあります。n = 2 の反例だけなら witness.py を実行してください。最小の n での反例で、最初に出る時刻を主張するものではありません。

## 軽い検査

```sh
python3 witness.py
python3 density.py
```

標準ライブラリだけで黒1マスから49マスの反例と21段間隔の上限を検査します。Pythonの -O や C++ の -DNDEBUG は使用しないでください。witness.txt、density.txt が期待出力です。

## 計算記録の再生成

Linux x86-64、リトルエンディアン、g++（C++17）、Python 3.12、NumPy 2.3.5 で確認しました。作業用ファイル wall.bin と forecasts.bin は各自で再生成できるため省きました。実行すると同名のデータと集計CSVを上書きします。

```sh
g++ -O3 -march=native -std=c++17 scan.cpp -o scan
g++ -O3 -march=native -std=c++17 forecast.cpp -o forecast
./scan
./forecast
python3 analysis.py
```

- scan.cpp は原点の左右対称性と外部の一様背景の反転を使い、全5,764,801時刻を更新。7段おきに壁の手前1,088マスを下位ビットから座標昇順に保存します。
- forecast.cpp は既知の壁と入力幅だけを更新に使います。未観測部分は一律に白か黒。正解列は採点だけに使い、初回不一致の遅れと最終色を記録します。analysis.py で選んだ検算例はPython整数を使う方法とも照合します。
- groups.csv は入力語の重複、最終色の分岐、答えが逆の組数、入力語ごとの少数派の件数の総和です。conflicts49.csv は両方の最終色を持つ49マスの全入力語と代表時刻。先頭0を残すため文字列として読んでください。
- curve*.csv の min_width_in_prefix は指定の標本群の中だけで、h 回先の色の区別に必要な幅。逆順に並べた語を辞書順にソートし、異なる出力で最長の共通部分を持つ隣接組を調べています。全時刻に対しては下限です。dごとに最終出力を読める共通の開始点を使います。
- forecast_summary.csv は二つの補完法の成績。errors343_*.csv は途中で一度でも誤った事例です。first_error_h の単位は壁の移動回数で、7倍すると段数です。

## 有限グラフの証明

```sh
g++ -O3 -march=native -std=c++17 bound.cpp -o bound
./bound 54 > check54.txt
diff log54.txt check54.txt
```

幅54で38,710,827状態を保持するためメモリを数GB使用します。状態は最下位が壁に最も近いマス。入力の高位部分を別の64ビット整数で更新する結果を128ビット版と照合します。標準出力は h と、その h 回先に対するグラフ上の十分幅。最終行は 3h−幅 の最大値です。標準エラーの edges は行き先の重複を含み得ます。前提は既存の wall_has、W_big、odd_cells です。

## 周期への補足検査

```sh
g++ -O3 -march=native -std=c++17 counts.cpp -o counts
./counts 40 > run40.csv
./counts 50 > run50.csv
g++ -O3 -march=native -std=c++17 -fopenmp period.cpp -o period
OMP_NUM_THREADS=2 ./period 72 2> run72.log
```

counts40.csv、counts50.csv は長さ1〜144標本についてグラフ上の黒の最少数・最多数を調べた補足記録です。本文の21段間隔の上限には軽い density.py だけで足ります。period.cpp は [元の周期探索](https://github.com/boijaaa/Epistemic-Exoskeleton/blob/main/experiments/v12_against_the_rule/clocks/search.cpp) を前後から照合するよう変更し、ログ half72.log と同じ幅94までに制限しました。幅28未満と幅60を超える一部の幅では行き止まりの除去だけを行います。幅94は行き止まりの除去のみです。非空で終わっても周期解の証拠にはなりません。
