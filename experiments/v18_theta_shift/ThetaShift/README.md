# ThetaShift の再現方法

2026年12月31日。最初に ThetaShift.md をお読みください。対象は LANA の具体版です。

## 同梱内容

- ThetaShift.lean が今回の新規モジュールです。原論文と LANA の両者の区別は本文に記しました。
- PoleLedger.lean は以前の証明群を統合した入力です。本体には IUT 形式化ライブラリ等からの改変箇所があります。元のコメントとライセンスを保持しています。
- check.mjs は追加パッケージを必要としません。check.out はその出力です。
- General.tail と Special.tail は、十分条件を外した際に残る課題を Lean にかけるための試行です。検証成功分には含めません。
- logs は検査の記録です。SHA256SUMS は配布ファイルの確認用です。

## 実行

展開後に ThetaShift ディレクトリに移動し、Lean 4.32.0 対応の環境で実行します。LANA の依存ライブラリを初回に取得するにはネットワークと十分なディスク容量が必要です。

```sh
sha256sum -c SHA256SUMS
node check.mjs > local-results.txt
diff -u check.out local-results.txt
export TEST_DIR="$PWD"
git clone https://github.com/lana-agents/iut.git lana
cd lana
git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
scripts/fetch-lake-cache.sh
lake build $(awk '/^import / && $2!="PoleLedger" {print $2}' "$TEST_DIR/PoleLedger.lean" "$TEST_DIR/ThetaShift.lean" | sort -u)
lake env bash -c 'export LEAN_PATH="$TEST_DIR:$LEAN_PATH"; cd "$TEST_DIR"; lean -o PoleLedger.olean PoleLedger.lean && lean ThetaShift.lean'
```

上の成功を確認してから、未解決の課題を別ファイルで確認できます。次の二つの検査は失敗するのが想定された動作です。

```sh
for f in General Special; do
  cat "$TEST_DIR/ThetaShift.lean" "$TEST_DIR/$f.tail" > "$TEST_DIR/$f.lean"
  lake env bash -c 'export LEAN_PATH="$TEST_DIR:$LEAN_PATH"; cd "$TEST_DIR"; lean "$1.lean"' _ "$f"
done
```

Lean の検査は LANA 内の定義・仮定の意味を原論文について認定するものではありません。数体上の具体的な曲線から Lean の入力データを得る部分と、有限性定理の適用は、本文の紙上での議論として検討してください。

## 検証記録の読み方

- base.log と base.exit は同梱した PoleLedger.lean の再コンパイル結果です。
- ThetaShift.log、General.log、Special.log は、依存モジュールを読み込んだ Lean 4.32.0 の Lean.Elab.process による検査です。General、Special は最後の公理出力を取り除いてから対応する tail を追加したので、単純なファイル連結とは診断の行番号がずれます。
- standalone.log と standalone.status は配布する ThetaShift.lean を別の Lean プロセスで直接読み込んだ記録です。
- github.json は前段の PoleLedger に同梱されていた参照先一覧です。今回使用したコードの固定版は本文と lean-toolchain を参照してください。
