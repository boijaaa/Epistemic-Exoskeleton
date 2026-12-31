# ThetaVolume と ThetaFinal の再現手順

[前編](ThetaVolume.md)と[後編](ThetaFinal.md)を一つの環境で検算できます。系3.12の全称命題は両版とも未証明です。

## 前編

- [ThetaVolume.lean](ThetaVolume.lean) は無限素点の寄与、有限素点の下限、合併版の最小深さ、倍点族の十分条件を扱います。公理依存の検査記録は [logs/volume/standalone.log](logs/volume/standalone.log) にあります。
- [Family.md](Family.md) は倍点族に関する紙上の証明です。Family.py は法11と191の剰余計算、Example.py は具体的な素数の検算を行います。residuegen.py は既存の除法多項式の評価コードを別ファイルに出力する任意の補助スクリプトです。
- [Open.tail](Open.tail) と [logs/volume/Attempt.log](logs/volume/Attempt.log) は前編の未完の試行です。

## 後編

- ThetaFinal.lean は任意のデータでの局所分岐・大域下限、レベル5の計算、外部評価を引数にした高さ・増加率の比較を扱います。
- Numeral.lean と Prime.lean は付録Aの族から取った n=17 の整数証明書と、二つの素数性の証明です。前者は Lean のカーネルによる計算を使います。
- Endgame.lean は具体例の比較と列に対する増加率の定理です。曲線の算術入力は報告書第3節と付録A、RateInputs に与える数論の根拠は第4節と付録Bで説明しています。数体版 abc の外部プロジェクトはインポートしていません。
- PoleLedger.lean、ThetaShift.lean は既存の依存コードです。改変元のクレジットを維持し、ライセンスを同梱しました。
- Example17.py、Legendre.py は数値の検算用です。各 .out は期待する出力です。列挙による無限族の証明を意図していません。
- Final.tail は未完成の IV 版と合併版の全称命題への試行です。成功モジュールには含みません。
- logs/ に直接コンパイルの出力と終了値があります。standalone が ThetaFinal、numeral・prime・endgame が同名の各モジュールです。Attempt.log は ThetaFinal.lean と Final.tail を連結し、同じ依存環境で Lean.Elab.process に渡した出力です。診断内の名前は Trial.lean です。

## 同梱記録と具体例の検算

展開先の ThetaVolume ディレクトリで実行します。Python 3.8 以上の標準ライブラリを使用します。audit.py はログと数値出力を検査します。Lean の再コンパイルは別に実行します。

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py
```

## Lean の再コンパイル

Lean 4.32.0 を使用できる環境で実行します。依存ライブラリの取得にはネットワークと十分なディスク容量が必要です。LANA のソースとビルドキャッシュは同梱していません。

```sh
export TEST_DIR="$PWD"
git clone https://github.com/lana-agents/iut.git lana
cd lana
git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
scripts/fetch-lake-cache.sh
lake build $(awk '/^import / && $2 ~ /^(Mathlib|Iut)\./ {print $2}' "$TEST_DIR/"*.lean | sort -u)
lake env bash -c '
  set -e
  export LEAN_PATH="$TEST_DIR:$LEAN_PATH"
  cd "$TEST_DIR"
  lean -o PoleLedger.olean PoleLedger.lean
  lean -o ThetaShift.olean ThetaShift.lean
  lean -o ThetaVolume.olean ThetaVolume.lean
  lean -o ThetaFinal.olean ThetaFinal.lean
  lean -s65536 -o Numeral.olean Numeral.lean
  lean -s65536 -o Prime.olean Prime.lean
  lean -o Endgame.olean Endgame.lean
'
```

以下は後編の未完の箇所を調べるコマンドです。前編の場合は ThetaFinal.lean を ThetaVolume.lean に、Final.tail を Open.tail に置き換えてください。二つの linarith が矛盾を導けず、非零のステータスを返す想定です。

```sh
cat "$TEST_DIR/ThetaFinal.lean" "$TEST_DIR/Final.tail" > "$TEST_DIR/Trial.lean"
lake env bash -c 'export LEAN_PATH="$TEST_DIR:$LEAN_PATH"; cd "$TEST_DIR"; lean Trial.lean'
```
