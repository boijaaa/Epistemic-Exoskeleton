# CarryBridge の再現手順

先に [研究報告](CarryBridge.md) をご覧ください。対象は LANA の形式化した命題です。証明済みのファイルと、未解決の一般化を試すファイルを分けています。

- CarryBridge.lean は前回の ThetaVolume.lean から取り込んだ17件と、今回の56件を含みます。末尾で各定理の公理依存を表示します。
- NormGrid.lean は前回の証明モジュールです。今回の証明と同じディレクトリに置いてください。LANA や既存の研究プロジェクトに由来する部分の出典とライセンスを同梱しています。
- Python の2本は標準ライブラリだけを使用します。計数に浮動小数点は使いません。
- logs/ に検査記録があります。Unconditional.tail だけは、未証明の一般化の確認用です。

## 数値検査

展開先の CarryBridge ディレクトリで次のコマンドを実行できます。

```sh
sha256sum -c SHA256SUMS
python3 residual_enumeration.py > local-enum.json
python3 relative_enumeration.py > local-rel.json
diff -u logs/enum.json local-enum.json
diff -u logs/rel.json local-rel.json
```

## Lean の再検証

Lean 4.32.0 と LANA の指定リビジョンを使用します。依存ライブラリの取得にはネットワークと十分なディスク容量が必要です。キャッシュが入手できない場合はソースからのビルドが必要です。

```sh
export TEST_DIR="$(mktemp -d)"
cp NormGrid.lean CarryBridge.lean Unconditional.tail "$TEST_DIR/"
cd "$TEST_DIR"
git clone https://github.com/lana-agents/iut.git lana
cd lana
git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
scripts/fetch-lake-cache.sh
lake build $(awk '/^import / && $2!="NormGrid" {print $2}' "$TEST_DIR/NormGrid.lean" "$TEST_DIR/CarryBridge.lean" | sort -u)
lake env bash -c 'export LEAN_PATH="$TEST_DIR:$LEAN_PATH"; cd "$TEST_DIR" && lean -o NormGrid.olean NormGrid.lean && lean CarryBridge.lean'
```

## 未解決の一般化の再現

上の検証まで終えた後、lana 内で以下を実行すると、空の観測集合と全素数集合で無条件に閉じる二つの試みを再現できます。各試行の末尾の linarith は失敗する想定です。この試行は別の証明が存在しないことを意味しません。

```sh
cat "$TEST_DIR/CarryBridge.lean" "$TEST_DIR/Unconditional.tail" > "$TEST_DIR/Attempt.lean"
lake env bash -c 'export LEAN_PATH="$TEST_DIR:$LEAN_PATH"; cd "$TEST_DIR" && lean Attempt.lean'
```
