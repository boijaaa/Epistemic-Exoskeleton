# The Invisible Shift — 観測できない整数部分

**初期Θデータにおける保存量の発見と、その識別限界**

[実験報告](ThetaJoint.md) · [Lean 統合証明](ThetaJoint.lean) · [公理の検査記録](logs/standalone.log) · [無条件での試行](logs/Negative.log)

3/5 と 8/5 は、小数部分も既約分母も同じです。何か所で同じ種類の情報を集めても、各値に整数を足す操作は見えません。では、格子を比較するときに、何を一緒に記録すればよいでしょうか。

この実験では、初期Θデータから決まる量のうち、分岐指数を使って正規化した値から共通の補助素数を復元できました。同時に、位数に一定の整数を加えると、その判定をすべて通りながら体積の見積もりが変わる局所数値族を作れました。元の深さを残せば、この違いを区別できます。

## 何が分かったか

| 問い | 結果 | 検査先 |
|---|---|---|
| 一つの初期Θデータに由来するとき、何が共通するか | 正規化した値の分母、全有限素点で使える元、体積行列の比例関係 | [分母](Joint.lean)・[共通の元](A.lean)・[体積](B.lean) |
| 何か所を見る必要があるか | 回路族では最も難しい矛盾に6行。合成表で補助素数の不一致を示すには、異なる2行があれば足りる | [探索と対照実験](lab/NOTES.md) |
| 選んだ位置をどう利用できるか | 重なりを二重に数えずに体積評価に使える。別途、候補の対応を固定する条件を検証した | [部分集合](Portions.lean)・[双対証明](Selected.lean) |
| LANA の系3.12の変種はどこまで証明できるか | 体積の下限を強め、十分条件を証明した。無条件の試行には不等式が1本残った | [十分条件と残る式](Residue.lean) |
| 保存量だけで十分か | 分母と小数部分が同じでも整数部分は際限なく増やせる局所数値族がある | [invisible_shift](Scalar.lean) |

**今回の範囲**　この局所数値族を実際の初期Θデータとして構成できるかは未解決です。LANA の無条件の変種も原論文の系3.12も証明していません。反例の主張もありません。合成表で十分条件に当てはまった件数は、前回の下限で26件、今回の下限で42件、整数シフト後は0件です。分母と小数部分だけを比べる方法の限界を示すための500件の試算です。

## どう接続したか

1. Shanti-Return の回路と合成数表で、選んだ複数行が同じ生成元を持ち得るかを照合しました。数表で照合できるのは共通分母の必要条件までです。
2. Rule73-Joint の時計の中心と壁から比較位置の候補を作りました。Aion–Kairos の `$A1` で選択履歴を再生し、Arise に質問と候補を選ばせました。
3. 選択頻度順に集めて16位置を覆った5枚を使い、v0.15 の `Rigid.dual` を適用できる条件を Lean で確かめました。5枚という数を数学的な最小値とはしていません。

発見した式の検査と、質問の効果の検査を区別しました。元表の並び順からも正解を推測できたため、[並べ替え後の対照実験](logs/order_control.json)を加えました。Arise の質問ありと無質問の平均効用は 0.42635 と 0.42607 で、質問の追加効果は確認できませんでした。数式の探索と証明の統合は別途行いました。

## ファイルの読み方

検査する証明は [ThetaJoint.lean](ThetaJoint.lean) です。個別のファイルは [組み立て用の素材](assemble.sh) です。[独立探索](blind/)と[初期案](initial/)には修正前の草案が含まれます。成功した証明と、[追加条件を外した試行](Negative.tail)は分けています。出典と詳細な仮定は[実験報告](ThetaJoint.md)にまとめました。

## 数値実験

Python 3.12.16、NumPy 2.3.5、g++ 14.2.0、bash の環境で実行しました。展開したディレクトリ内で実行します。

    sha256sum -c SHA256SUMS
    python -B verify.py
    python -B verify.py --replay

通常の検査では保存した検証ログを監査し、表を並べ替えた対照実験を再計算します。--replay は一時ディレクトリ内でデータ作成、仮説採点、質問学習、マスク選択、双対証明の表の生成、数値対照、Lean ソースの組み立てを再実行し、11ファイルを照合します。独立探索で仮説を考えた過程や Lean コンパイル自体は再実行しません。

- lab/gen.py は合成データを作ります。opaque/train.json だけを匿名探索の入力にしました。logs/locked に仮説・訓練表・評価表のハッシュがあります。data/*_hidden.json は評価用の真値と数値対照用です。
- lab/pipeline.py は Shanti の回路表を再計算し、joint.cpp を一時ディレクトリで実行して、lab/search.py 経由で engine 内の Arise と $A1 を使います。logs/pipeline.json は全候補のマスク、質問、選択頻度、履歴、対照結果を含みます。
- lab/certify.py は評価用マスクを集計して logs/rigid.json と Selected.lean を作ります。lab/budget.py は logs/budget.json を作ります。合成データの比較では各行を左から順に時計の位置に割り当てています。余った位置は空です。
- 統合版の組み立ては bash assemble.sh です。個別の Lean ファイルは組み立て用の素材を含みます。initial と blind は失敗も残した草案です。全てのファイルを一括でビルドする用途は想定していません。

## Lean 検査

以下は Lean 4.32.0 を使用する例です。固定版の LANA による依存物が必要です。プロジェクト外に展開した本ディレクトリを TEST_DIR とします。

    export TEST_DIR="$PWD"
    git clone https://github.com/lana-agents/iut.git lana
    cd lana
    git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
    scripts/fetch-lake-cache.sh
    lake build $(awk '/^import / {print $2}' "$TEST_DIR/ThetaJoint.lean")
    lake env lean "$TEST_DIR/ThetaJoint.lean"

上記の固定版のビルド済み依存物を利用しました。ビルド用キャッシュのキーは 38c737c14159 です。探索の出発点と前回作成した ClockTheta.lean の一部は、以前の LANA のコミット 2a0dc7ab2249ef2e2a156e50760d0bf9e43944a1 を参照しています。今回の最終検査は新しい版で行いました。

無条件の試行だけを再現するには、上記の lana ディレクトリで次を実行します。ここは意図的に未解決の目標が1本残ります。

    cat "$TEST_DIR/ThetaJoint.lean" "$TEST_DIR/Negative.tail" > "$TEST_DIR/Unconditional.lean"
    lake env lean "$TEST_DIR/Unconditional.lean"

logs/Negative.log は ClockTheta を事前に読み込み、追加分と Negative.tail を連結した Lean フロントエンドでの結果です。行番号は単独版と異なります。logs/initial*.log は初回の失敗記録です。完成版の結果は logs/standalone.log と logs/exitcode.txt です。

## 再利用した素材

出典の固定リンクは ThetaJoint.md にあります。[ClockTheta.lean](ClockTheta.lean) には LANA 由来の証明と Epistemic-Exoskeleton の時計および桁の計算が含まれます。Rigid.lean は同リポジトリの v0.14 any_base.lean、v0.15 Shapes.lean と RigidBase.lean の必要部分を Lean 4.32.0 向けに修正しました。lab/ShantiJoint.py は直前の JointReview の実装です。ライセンスは LICENSE-EE、LICENSE-Aion-Kairos、LICENSE-Shanti、LICENSE-LANA にあります。
