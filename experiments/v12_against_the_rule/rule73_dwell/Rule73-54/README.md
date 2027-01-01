# Rule73 — 初めて予測が外れる直前の形

> [再現用ZIP](../Rule73-54.zip) を別のディレクトリに展開してから検査してください。大きなデータはZIPに収録しています。全7件の[横断検査](../README.md#検算)も利用できます。

本文は Rule73-54.md。Python 3.12、NumPy、g++、Linux x86-64 で検査しました。Python の -O や C++ の -DNDEBUG は使わないでください。CSVの2進列は文字列として読み込みます。

## 短い検査

```sh
python3 structure.py
python3 inspect_cases.py
python3 more.py
python3 memory.py
python3 verify_link.py
```

structure.py は標準ライブラリだけを使います。以前の壁の証明にある wall_has、W_big、odd_cells を前提に、初期の4遷移も直接確認します。inspect_cases.py は audit.npz から、全予測の判定と誤りを集計し、警告や誤りがある例を整数のビット演算で再計算します。verify_link.py は前回の errors343_0.csv と errors343_1.csv を照合します。

audit.npz は各時刻の壁の隣の実測色、全予測の出力と初回のずれ、幅を変えた予測値、白・黒いずれかで途中の誤りがあった例と、今回または直前に5方式の答えが割れた例の実際の1,088マスを収録します。各 votes の下位10ビットは初回誤りの標本番号（0なら途中の誤りなし）、次のビットは最終予測値です。警告には最終予測値しか使いません。probe の下位3ビットは順番に329、315、371マス幅の最終予測値です。

## 黒1マスからの再計算

以下の操作は同名の出力を上書きします。作業ファイルとして約200 MB、計算に数分程度かかります。正解を参照するのは採点だけです。

```sh
g++ -O3 -march=native -std=c++17 scan.cpp -o scan
g++ -O3 -march=native -std=c++17 -fopenmp ensemble.cpp -o ensemble
g++ -O3 -march=native -std=c++17 -fopenmp probe.cpp -o probe
g++ -O3 -march=native -std=c++17 -fopenmp widths.cpp -o widths
export OMP_NUM_THREADS=6
./scan
./ensemble 0 823200 old.bin
./ensemble 823543 1323543 hold.bin
./probe
./widths
python3 inspect_cases.py --compact
python3 more.py
python3 memory.py
python3 verify_link.py
```

scan.cpp は奇数段の無限遠が黒になることと左右対称性を用い、時刻0から9,267,201までを直接更新します。wall.bin は7段に1回、壁のすぐ内側1,088マスを座標の昇順・下位ビットから記録します。ensemble.cpp は予測用の配列に343マスだけをコピーし、実測した未来の色とは答えを出した後で比較します。

- dictionary.csv は幅7全12通りの未来の色。y0_to_y7 は現在を含む8標本です。
- old は前回分、hold は追加50万件。split は黒補完の予測途中で誤った全件。endpoint_error が1の行は最終色も誤ったものです。
- events は最終誤りの初回ずれを絶対時刻で束ねた表。alerts は5方式で警告した例と見逃した最終誤り。results は手法別の成績です。
- warnings.csv は警告のみでの検出と、警告が出た場合だけ内側28マスを追加で読む場合の成績です。always は全件で追加28マスを読んだ参考値です。
- memory_widths.csv は直前の警告を1回だけ引き継いだときの追加幅0〜28の全結果です。memory_triggers.csv は全追加観測箇所と、16、17、18、21マス追加した場合の最終色です。判定には今の警告と直前の警告の論理和を使い、次に保存するのは今の警告だけです。
- widths.cpp は幅371についてビットの並べ方を反対にし、128ビット演算で照合します。全件について毎回の答えと途中の初回誤りを記録したものが audit.npz の w371 です。研究に使用した原データは黒1マスからの軌道だけで、外部の学習済みモデルは使いません。
