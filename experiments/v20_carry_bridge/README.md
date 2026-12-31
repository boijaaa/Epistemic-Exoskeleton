# v0.20　CarryBridge — 不等式を確かめるには、何か所を見ればよいか

[研究報告](CarryBridge/CarryBridge.md) · [Lean ソース](CarryBridge/CarryBridge.lean) · [検査の記録](CarryBridge/logs/CarryBridge.log) · [再現用 ZIP](CarryBridge.zip)

[筆算の最短桁数](../v13_carry_the_one/)では、観測した答えと矛盾しない別の規則を作り、足りない手がかりを特定した。今回は同じ方法を、LANA が形式化した IUT III 定理3.11と系3.12の関係に適用する。**一般の初期Θデータで系3.12が成立するかは未解決である。**

## 全部の値を確定する必要はあるか

4か所の寄与が 3、2、1、1 で、合計が5以上だと確かめたい。最初の2か所を確認すれば十分だ。さらに最初の2か所の差が1だと分かっていれば、最初の値が3だと確認するだけで2番目も2と決まる。残る2か所は非負ならいくらでもよい。

この考えを素数ごとの寄与に移す。先に確保できる体積を引き、残った不足額に達するまで局所的な証拠を足す。置換を含めた版では、各組で必要な補正を保証するラベルが一つあれば、その組については十分になる。

## 何を検証したか

| 結果 | 根拠 |
|---|---|
| 観測を固定しても成否が分かれる範囲 | 抽象パッケージの `splits_iff` と `literal_splits_iff`。実際の曲線の反例は構成していない |
| 置換込み版を局所証拠に分解 | `one_label`、`literal_by_site`、`literal_iff_evidence` |
| 証拠を集める素数の最小件数 | `literal_minimum`。1素数を1件として寄与を足す方式に限る |
| 観測間の差が既知の場合 | `relative_minimum` と `literal_relative`。差を入手する費用は含まない |

[個別の全列挙](CarryBridge/logs/enum.json)では正の不足額を扱う3,072例、[グループ分けの全列挙](CarryBridge/logs/rel.json)では46,080例で、式と候補の列挙が一致した。後者の成立23,040例のうち17,646例で、既知の差を使うと追加で確認する絶対値の件数が減った。いずれも人工データである。

## 残った問い

初期Θデータごとに、必要額に届く局所証拠が必ず存在するか。[追加条件を外した2件の試行](CarryBridge/Unconditional.tail)と[未解決の式](CarryBridge/logs/Attempt.log)は、検証に成功した宣言から分けた。選択素数13の例については [ThetaShift](../v18_theta_shift/) も参照。

## 再現

リポジトリのルートで次を実行する。Python 3.12 の標準ライブラリだけで動作する。

```sh
python3 -B experiments/v20_carry_bridge/verify.py --replay
```

ZIP と展開済みファイル、SHA-256、保存済みの公理依存73件（今回56件、[ThetaVolume](../v19_theta_volume/ThetaVolume/ThetaVolume.lean) 由来17件）、未解決の2件を照合した上で、Python の全列挙を再実行する。Lean 4.32.0 と固定版 LANA による証明の再検査は[別手順](CarryBridge/README.md)で行う。
