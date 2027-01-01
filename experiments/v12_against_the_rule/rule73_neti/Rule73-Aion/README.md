# 規則73　壁の内側の一致と分岐を検査する

本文は Rule73-Aion.md。新たな検査は数学的議論とプログラムによる。各ファイルの標本番号は0始まり。保存した窓は最下位ビットが壁のすぐ内側に対応する。

## 検査の順序

ZIPを展開したディレクトリで実行する。検査用の assert を無効化しない。試験環境はリトルエンディアンの Linux x86-64、Python 3.12、NumPy 2.3、GCC 14。短い検査は Python の標準ライブラリだけを使う。

```sh
sha256sum -c MANIFEST.sha256
bash verify.sh short
```

短い検査は保存された行を起点とする。標本の出所を一から再計算する方法は下記の full を参照。record.py は512ビットの入力の全補完を包含して +182 での分岐を確認する。matching.py は幅1〜107で選んだ組の分岐を y.bits で照合する。preimage.py と dpcheck.py は逆の順番で入力を探索する。空集合だけが不可能の証拠である。五つの接続は seams.py で確認する。前の2行については audit.py が追跡を、certify.py が最小幅119と125を扱う。

```sh
bash verify.sh
```

標準の検査は NumPy と g++ も使い、候補選択と遷移グラフの全列挙を追加する。all.log の列は幅、頂点数、全頂点で保証される経過標本数 h、3h から幅を引いた値。trace.csv の need_I、need_J は1段階ずつ遡った保守的な十分幅で、certified.txt の最短幅とは別の値である。

```sh
bash verify.sh full
sha256sum -c MANIFEST.sha256
```

full は時間がかかる。黒1マスから標本0〜5,501,749を再計算し、352,112,000バイトの wall512.bin を作る。実行ファイルとこの大きなファイルは同梱していない。seed.cpp は Rule73-Dwell-Relay の clock.cpp を幅512に拡張したもの。例示以外の標本数で使わないこと。先頭140標本までの初期化と各ブロックの境界はこの用途で検査している。validate.py は隣接する全標本の確定509マスを照合し、先頭12,001標本だけは直接更新とも照合する。

ladder.cpp は最初の組を選び、suffix.cpp は y.bits から最長一致と末尾の重複を独立に計算する。aligned.cpp は本文第7節の27回目までを検査し、verify_counts.py は残った29件を点検する。aligned.log の survivor の4列は最後の標本、標本間隔、反復語長、比較した幅。obstruction.cpp は開始条件を緩めた別の29回目の検査である。

## 以前の記録と比べる場合

y.bits は先行実験で保存した920万標本の幅7から最下位ビットを取り出したもの。各バイトを下位から読む。最初の5,501,750標本のみ今回の幅512との比較が可能である。元のZIPが手元にある場合は次の手順で照合できる。

```sh
python3 compare_prior.py /path/to/Rule73-Dwell-Relay.zip
python3 future.py /path/to/Rule73-Dwell-Relay.zip
sha256sum -c MANIFEST.sha256
```

候補選択は保存した archive.npz と test.npz を使う。標本抽出からやり直すときは wall512.bin を作った後に python3 active.py generate と python3 holdout.py を順に実行する。NumPy の版によって抽出順や圧縮ファイルのバイト列が異なる可能性がある。active.csv は対象を候補に含めた試験、holdout.csv と test.csv は過去32候補のみを使った探索と検査の記録である。splice.csv の最終列は −1 が奇数位置の制約違反、0 が判定保留、正数が直前の行の候補が消えた最初の幅を表す。

元の記録と証明の所在は本文のリンクを参照。作業用の生成物は実行場所に書き出すため、原本を残す場合はコピーしたディレクトリで実行する。
