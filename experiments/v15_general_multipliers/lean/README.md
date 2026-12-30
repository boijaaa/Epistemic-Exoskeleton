# v0.15　筆算を1問で決める最短桁数の形式証明

**基数を変えても成立する×5〜×9の最短公式、整数流の最小化式、大きな基数で最大組数から最短値が決まる定理を、Lean 4.13.0 で証明しました。** [Results.lean](Results.lean) では、任意の基数と倍率で最短値を求める有限探索を定義に使い、これらの式が同じ値を与えることを示します。

[v0.14 の定義](../../v14_elementary_my_dear/any_base.lean)を読み込みます。問題は、右端から処理し初期記憶が0の筆算について、入力と同じ桁数の答えだけを見せる例題1問で、全入力に対する答えまで決められるかです。上位の0も桁数に含め、最後の繰り上がりは見せません。基数を b、倍率を m、最短桁数を L とします。b ≥ 2、m ≥ 2 で記憶は m 種類です。m が0と1のときは1種類とします。

| 読みたい結果 | 定理とファイル |
|---|---|
| 全倍率で最短値が求まる | [Length.correct](Results.lean) |
| ×0〜×10で m < b の場合をまとめて扱う | [Length.through_ten](Results.lean) |
| 第1節の下界を最大にする指数 | [Parity.best](Parity.lean) |
| 条件を満たす整数流と例題の存在が同値 | [Flow.length_iff](Flow.lean) |
| 整数流の最小費用から L を得る | [Flow.minimum_circulation](FlowCirculation.lean)、[Length.flow](Results.lean) |
| ×9以上の分割の一意性と組数 | [Wide.all_group_counts](EvenCount.lean) |
| ×9〜×40の全基数での上界と下界との差 | [Wide.interval](native/CheckedTable.lean)、[Wide.difference](WideGaps.lean) |
| 最大組数から L を得る | [Coverage.maximum_formula](Hall.lean)、[Length.groups](Results.lean) |
| 倍率が基数を超える場合の上下界と厳密な探索 | [Arbitrary.arbitrary_bounds](Arbitrary.lean)、[ShortestBFS.exact_correct](ShortestBFS.lean) |

## 全基数での最短桁数

以下の表は **m < b** の範囲です。定理の `Shortest` は、表示した長さで足りる例があることと、それより短い例では足りないことの両方を含みます。

| 倍率 | 最短桁数 L | Lean での証明 |
|---|---|---|
| ×0、×1 | b | [times01](Low.lean) |
| ×2 | 3b | [times2](Low.lean) |
| ×3 | ⌊9b/2⌋ | [times3](../../v14_elementary_my_dear/any_base.lean) |
| ×4 | 6b | [times4](../../v14_elementary_my_dear/any_base.lean) |
| ×5 | ⌈15b/2⌉ | [times5](Exact.lean) |
| ×6 | 9b + 1 | [times6](Exact.lean) |
| ×7 | ⌈21b/2⌉ + 1 | [times7](Exact.lean) |
| ×8 | 12b + 2 | [times8](Exact.lean) |
| ×9 | ⌊27b/2⌋ + 3 | [times9](Exact.lean) |
| ×10、奇数基数 | 15b + 4 | [times10_odd](Exact.lean) |
| ×10、偶数基数 | 15b + 4 または 15b + 5 | [times10_even](Exact.lean) |

偶数基数の×10でどちらが最短かは未決です。12進では184桁と185桁の2候補で、185桁の実例があります。

### 90件の開始例から無限に多くの基数へ

[補遺](../times_5_to_8/)と[本編](../)の最短公式を、複数の倍率で共通の分割から行を選ぶ方法で証明しました。手書きの証明と異なる分割を使う場合があります。×5〜×10の下界は [Bounds.lean](Bounds.lean)、それに達する例題の構成は次の4段階です。偶数基数の×10だけは構成長が下界を1桁上回ります。

1. **名前の一意性を証明する。** [Shapes.lean](Shapes.lean) に偶数基数の5行と10行、奇数基数の10行の3種類の分割を定めました。各自由組について本来の名前の重みの合計が、ほかのどの名前よりも小さくなるようにします。名前は各位置で全種類を1回ずつ使い、総和は固定されるので、別の付け方は存在しません。[RigidBase.lean](RigidBase.lean) では行を選んでもこの一意性が保たれることも証明します。
2. **基数に上限を置かずに重みを検査する。** [係数表](RigidData.lean) は線形計画で見つけた整数です。両端6位置ずつと中央部の偶奇とで式を分け、基数と位置の一次式を使います。[RigidLinear.lean](RigidLinear.lean) と [RigidBand.lean](RigidBand.lean) で、対の左右に余白を増やしたときにも重みの差が正に保たれることを証明します。これにより [偶数基数](RigidEven.lean) と [偶数基数の×5](RigidFive.lean) は16進から、[奇数基数](RigidOdd.lean) は17進から成立します。
3. **繰り上がり先の個数をそろえる。** 各 m で 16 ≤ a < 16+2m の各基数に対する数字の置換、基準組の代表、行ごとの代表のビット列を収録しました。[Start.lean](Start.lean) の検査が、このデータから各組に代表が一つあり、行ごとの入数と出数が一致することを導きます。6倍率で合計90件です。
4. **基数を増やす。** どの b ≥ 16 にも b = a + 2mk を満たす開始例が一つあります。[Strip.lean](Strip.lean) と [Stretch.lean](Stretch.lean) は位置7と8の間に一度に 2mk 個の位置を挿入できることを示します。古い対の相手が変わる場合を含め、各組に代表が一つずつ残ります。[Insert.lean](Insert.lean) で全行の入出数の一致と代表数の増分 m²k を証明し、[Assembly.lean](Assembly.lean) で第3節の構成につなぎます。

16進未満で m < b の45件は v0.14 の既存定理と整数重みの有限証明書を用います。各倍率について小基数の検査と、任意の k に対する構成がそろったところで [Exact.lean](Exact.lean) が下界と照合します。

| 倍率 | 16進未満 | 16進からの開始例と延長 |
|---|---|---|
| ×5 | [Small5](Small5.lean) | [Upper5](Upper5.lean) |
| ×6 | [Small6](Small6.lean) | [Upper6](Upper6.lean) |
| ×7 | [Small7](Small7.lean) | [Upper7](Upper7.lean) |
| ×8 | [Small8](Small8.lean) | [Upper8](Upper8.lean) |
| ×9 | [Small9](Small9.lean) | [Upper9](Upper9.lean) |
| ×10 | [Small10](Small10.lean) | [Upper10](Upper10.lean) |

## 11進から13進の個別の検証

[Eleven.lean](Eleven.lean) の `Eleven.all_digits` は、11進の全1桁倍率 2 ≤ m < 11 を一つの定理にまとめています。`Shortest` には、もっと短い例題では足りないことと、その長さで足りる例題の存在の両方が含まれます。

| 11進 | ×2 | ×3 | ×4 | ×5 | ×6 | ×7 | ×8 | ×9 | ×10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 最短桁数 | 33 | 49 | 66 | 83 | 100 | 117 | 134 | 151 | 169 |

×3 と ×4 は v0.14 の定理を適用しています。×2 は `Eleven.twice`、×5〜×10 は [Examples.lean](Examples.lean) の証明書を使っています。

| 基数・倍率 | Lean で確認した結論 | 定理 |
|---|---|---|
| 12進 ×9 | 最短165桁 | `Examples.shortest12_9` |
| 12進 ×10 | 最短は184桁または185桁。185桁の実例あり | `Eleven.twelve_times_ten` |
| 13進 ×9 | 最短178桁 | `Examples.shortest13_9` |
| 13進 ×10 | 最短199桁 | `Examples.shortest13_10` |

## 本編の各節に対応する定理

### 第1節　倍率の偶奇に応じた下界

[Parity.lean](Parity.lean) の `Parity.lower_bound` は、b ≥ m ≥ 2、0 ≤ i < b のすべてで本編の下界を与えます。`Parity.best` は 2ⁱ ≥ ⌊m/2⌋ となる最初の i が、この下界を最大にすることを示します。奇数倍率では組数の上限を切り捨てるところまで含みます。

### 第2節　例題の最短化を整数流で解く

[Flow.lean](Flow.lean) では、基数 b と倍率 m が b ≥ m ≥ 2 のとき、長さ n の例題があることと、追加費用 q の実行可能な流れがあって n = 1 + mb + q となることが同値です。`Flow.minimum` は最小の q が存在して q ≤ mb−m となることも示します。

- [FlowGraph.lean](FlowGraph.lean) の `Network` では N に各場面の最初の使用、Q に繰り返しの使用を入れます。要素はどちらも組から組への辺で、同じ辺の出現数が整数流の大きさです。Q の長さが費用です。
- 例題から流れを得るときは、一つの組を作るのに必要な併合回数を [FlowCount.lean](FlowCount.lean) で数えます。逆に、組の間の流れから例題を得るときは、[FlowPairs.lean](FlowPairs.lean) と [FlowBins.lean](FlowBins.lean) で連結な二部グラフを構成し、`Network.trail_of_flow` で一筆書きを作ります。
- [FlowCirculation.lean](FlowCirculation.lean) は、接続を固定したときの下限付き整数循環との同値性、各辺に必要な流量の有限上限、最小費用による最短桁数の式を証明します。Python 版の実装の正しさを仮定しません。

[FlowSearch.lean](FlowSearch.lean) の `FlowSearch.exact_correct` は分割と整数流を列挙する有限探索が最短値を返すことを示します。`FlowSearch.agrees_with_bfs` により、b ≥ m ≥ 2 の全範囲で、第9節の探索と同じ値になることが分かります。

### 第3節　グループ分けから1問を作る

[Representatives.lean](Representatives.lean) の `Representatives.realize` は、各場面から同じ行の代表へ写す関数 f を受け取ります。f を2回適用しても結果が変わらず、各行に代表でない場面があり、名前の付け方が一意で、行ごとの代表の出入りが等しければ、代表数 G に対して長さ 1+2mb−G の例題が存在します。

[Chains.lean](Chains.lean) は各組を代表で終わる道にします。[Circuit.lean](Circuit.lean) では行き先と使用回数が同じ場面の後続を交換し、別々の成分をつなぎます。次数の保存と連結性を示し、v0.14 の `Recipe.euler` を適用して、例題の長さと `EnoughByAnswer` を証明します。この段階で一筆書きが可能と仮定する必要はありません。

### 第4節　全1桁倍率で使える上界と収束

[General.lean](General.lean) の `General.main` は、任意の b ≥ m ≥ 2 について、最短長 L が存在して次が成立することを証明します。a = m + ((b−m) mod 2m) とします。

- L ≤ 1 + 2mb − m − m⌊(b−a)/2⌋
- 3mb ≤ 2L+1、かつ 2L ≤ 3mb+3m²
- 任意の正整数 d に対し、b ≥ 3dm なら d |2L−3mb| ≤ mb

最後の不等式を 2dmb で割ると、L/(mb) と 3/2 の差は 1/(2d) 以下です。倍率を固定して基数を増やした場合に加え、m/b が 0 に近づく場合にも使えます。Lean では整数の不等式までを直接証明し、実数の極限ライブラリは使っていません。

| ファイル | 担当する証明 |
|---|---|
| [DigitLift.lean](DigitLift.lean) | 数字の全単射、繰り上がりの保存、基準組の代表、基数を増やしたときの代表数 |
| [Greedy.lean](Greedy.lean) | 第4節の自由組を逆順に確定し、一意性を証明 |
| [Owner.lean](Owner.lean) | 位置と実際の数字を対応させ、各場面から代表への写像を構成 |
| [Quota.lean](Quota.lean) | 代表の行別個数を実際の筆算の出入りに変換 |
| [Asymptotic.lean](Asymptotic.lean) | v0.14 の下界と上界から誤差を評価 |
| [General.lean](General.lean) | 分割、代表、閉路を接続し、上界の構成と両側評価を証明 |

### 第5・6節　倍率を限定しない一意性の証明

[整数の重みによる一意性](RigidBase.lean)を何段階かに分けて使います。各位置にすべての名前が1度ずつ現れるため、名前と位置に付けた重みの総和は一定です。どの組でも元の名前が最安なら、名前を変えられるのは同額の組だけです。この同額の候補だけを対象に、別の重みを適用できます。

- 奇数基数では [OddExtended.lean](OddExtended.lean) と [OddCosts.lean](OddCosts.lean) で、奇偶の偏りを使って担当する側を決め、端の特別な組に整数の重みを付けます。最後に、距離 d の対を距離 u の行へ移す費用の増加が (u−d)² になる重みで、すべての対を固定します。[OddAll.lean](OddAll.lean) がこの議論を一つにします。
- 偶数基数では [EvenWeights.lean](EvenWeights.lean) と [EvenCosts.lean](EvenCosts.lean) の重みで、追加された行の端の組が本来の名前をもつ場合に限って最安になることを示します。次に、[EvenPairs.lean](EvenPairs.lean) で、距離の絶対値が7を超える対を固定します。残る最初の10行は [RigidEven.lean](RigidEven.lean) の一意性に帰着します。[EvenAll.lean](EvenAll.lean) の `Wide.valid_ev` は、16以上の偶数基数について、基数以下の行数すべてが対象です。

10・12・14進は [EvenSmall.lean](EvenSmall.lean) で整数重みを直接検査します。これで [奇数基数の分割](OddValid.lean) と合わせて、すべての 9 ≤ m < b を扱えます。[OddCount.lean](OddCount.lean) と [EvenCount.lean](EvenCount.lean) は実際の組数を数え、`Wide.all_group_counts` が両方をまとめます。ここで証明したのは指定した組数をもつ一意な分割の存在です。各行の代表の割り当ては次の節で扱います。

### 第7節　開始例の検査と全基数への延長

[WideData.lean](WideData.lean) は基数の偶奇ごとに表の組数 G を定義します。計算上は `Wide.loss` を使い、G = m⌊b/2⌋ + 3 − loss と書きます。[WideSeries.lean](WideSeries.lean) の `Wide.upper` は構成長 1 + 2mb − G です。

- **開始例を検査する。** 開始基数 a について、数字の置換、基準組の代表、各位置が代表かを示すビット列を受け取ります。[Wide.test](WideData.lean) は基数・倍率・組数も照合します。[Strip.partsAt](Start.lean) が検査結果から各行の代表と入出数の条件を導きます。Python による代表の探索法が正しいと仮定する必要はありません。
- **開始例を延長する。** 挿入位置は本編の w と w+1 の境界です。最初に挿入する位置を ℓ = w+1 とし、c = 2ℓ−1 と置きます。[奇数基数](WideOddGrow.lean)と[偶数基数](WideEvenGrow.lean)で位置表の形が保たれることを証明しました。a ≥ c なら、[Wide.step](WideSeries.lean) が任意の k ≥ 0 について b = a + 2mk に延長し、代表数が m²k 増えることを示します。a < c ではその基数の証明書を直接使います。
- **すべての基数を覆う。** [Wide.all_bases](WideSeries.lean) は 9 ≤ m ≤ 40、m < b の任意の b を上の形に直します。仮定は、連続する小基数と各倍率の 2m 個の剰余類について `checkAll` を通過した表があることです。これが有限部分と一般証明の接点です。
- **下界との差を計算する。** [Wide.difference](WideGaps.lean) は[差の表](../gaps.csv)の32行を基数の上限なしに証明します。表の各値は構成長から第1節の下界を引いた値であり、最短値から何桁余分かの上限です。たとえば×11の構成では奇数基数で1桁、偶数基数で3桁の幅が残ります。

[CheckedTable.lean](native/CheckedTable.lean) では[保存済みの置換](../permutations.json)から [cases.py](cases.py) が復元した2,192件の開始例を Lean の `native_decide` で検査します。うち1,568件が延長用です。`Wide.through_forty` がこの有限検査と延長をつなぎ、`Wide.interval` が第9節の最短値を下界と構成長の間に挟みます。この2定理では `Lean.ofReduceBool` により Lean の実行系を信頼します。×5〜×10の[最短公式と上下界](Exact.lean)は、ここで使う有限表と実行系への追加の信頼に依存しません。

### 第8節　大きな基数では最大組数だけで最短値が決まる

m ≥ 9、b ≥ 64m² のとき、[Coverage.maximum_formula](Hall.lean) が一意な分割の最大組数 Gmax の存在と **L = 1 + 2mb − Gmax** を同時に示します。仮定はこの2つの数値条件だけです。

分割の位置に数字を割り当てる順列を一様に選びます。空でも全体でもない行集合を一つ固定し、二つの位置の数字を交換して、代表の候補を含む組が足りない順列の割合を上から評価します。Lean では順列の個数を比較して、失敗する割合が (11/30)ᵐ 以下となることを証明します。行集合は 2ᵐ 個しかないため、すべての条件を満たす割り当てが存在します。最後にホールの結婚定理で代表を選びます。[二重計数による証明](Hall.md)に各段階の式とファイルをまとめました。

### 第9節　倍率が基数以上でも1問で決まる

[Arbitrary.lean](Arbitrary.lean) の `Arbitrary.arbitrary_bounds` は b,m ≥ 2 に対し、最短長 L が存在し、bᵏ ≥ m を満たす任意の k について次が成り立つことを証明します。

**mb+1 ≤ L ≤ mb(3k+1)+2k**

0 を k 桁続けて隠れた記憶を読み出します。上界は実際に入力列を構成して証明しています。下界は、最終桁より前に見なかった場面の遷移だけを変え、その入力数字に対する固定点が増減するようにします。全入力で等価なら記憶の置換で遷移が一致するので、固定点の増減は不可能です。本編の入次数を使う論証と同じ下界です。`same_as_times` は m ≤ b の範囲で v0.14 の機械と一致することを示します。

#### すべての倍率の最短値を有限探索で定める

[ProductGraph.lean](ProductGraph.lean) は (mb) の mb 乗個の表を列挙し、本物と候補を同時に動かすことで全入力に対する等価性を判定します。[ShortestBFS.lean](ShortestBFS.lean) は、各入力の後で出力が食い違った候補を取り除きます。等価でない候補がすべて消える最初の深さを、長さの上限まで順に調べます。上限は第9節で証明したものです。

`ShortestBFS.exact_correct` はこの方法の正しさを全 b,m ≥ 2 について証明します。`ShortestBFS.binary_twice` では2進×2を実際に評価し、最短が6桁であることをカーネルで検査します。一般に候補数は極めて大きく、探索が短時間で済むという保証はありません。

## 有限例の一意性をどう検査するか

[Weight.lean](Weight.lean) では名前 v と数字 p の組に非負整数の重み W(v,p) を付けます。自由組ごとに、元の名前を付けた重みの和がほかのどの名前よりも小さくなるようにします。基準組は既に固定されています。

数字ごとに全名前を1回ずつ使うので、名前を付け替えても全体の重みの和は一定です。一組でも違う名前を付けると総和が増えてしまい、矛盾します。これが `Weight.unique` です。重みの発見には線形計画を使いましたが、各例の重みと組をソースに残し、証明は厳密な整数だけで再検査できます。この条件は十分条件で、重みが見つからない場合に一意性を否定することはできません。

`Weight.produce` は、与えられた値 N から b 進で n 桁を取り出し、全場面が最終桁より前に出ること、グループの連結性、重複のない被覆、重みの不等式を調べます。[Bounds.lean](Bounds.lean) は ×5〜×10 の下界を全基数 b ≥ m で検証します。有限例では下界と構成長を比較します。

## 再現

リポジトリ全体を取得し、ルートで実行します。Lean 4.13.0 と Python 3.10 以上の標準ライブラリを使います。外部の Lean パッケージや線形計画ソルバーは不要です。

```sh
python -B experiments/v15_general_multipliers/lean/check_lean.py --with-table
```

[検査スクリプト](check_lean.py) は空の一時ディレクトリを作り、v0.14 の `any_base.lean` から依存順にコンパイルします。Lean のパスは `--lean`、並列数は `-j` で指定できます。メモリ使用量を抑えたい場合は `-j 1` を使います。

| 検査 | 内容 | 許容する公理 |
|---|---|---|
| 通常の検査 | 一般定理、×5〜×10の小基数45件と開始例90件、×9〜×40の表から全基数への推論と差の証明 | `propext`、`Classical.choice`、`Quot.sound` |
| `--with-table` の追加検査 | 第7節の開始例2,192件から上界と区間を得る2定理 | 上記と `Lean.ofReduceBool` |

通常の検査だけを行う場合は `--with-table` を外します。スクリプトは主要定理の公理依存を個別に確認し、さらに v0.15 の通常部分にある全定理宣言を走査します。非公開の補題や自動生成された定理も対象です。未証明の箇所や想定外の公理があれば停止します。[×5〜×8の例題](../times_5_to_8/examples.csv)と[×9以降の例題](../examples.csv)から [Examples.lean](Examples.lean) の10件の入力値・桁数・積の下位桁を照合し、差の表も全32行を照合します。

追加検査では一時ディレクトリに `all.txt` を生成して `native/CheckedTable.lean` をコンパイルします。1行は倍率、基数、組数、数字の置換、基準組の代表、行別のビット列を空白で区切ったものです。[SeedCheck.lean](SeedCheck.lean) は同じ形式を先頭から順に調べ、失敗した基数と倍率を表示する診断用プログラムです。

## 未解決の問題

偶数基数の×10で構成を1桁短くできるか、一般の最大組数はいくつか、全倍率に共通する簡単な最短公式があるかは未解決です。第9節の有限探索が最短値を返すという定理は、探索の効率までは保証しません。
