# Epistemic Exoskeleton

**推論が行き詰まったとき、次に何を調べるかを、観測された失敗から選べるか。**

[Aion-Kairos](https://github.com/boijaaa/Aion-Kairos) で扱った仮説の保留、質問の選択、再分岐を出発点に、問題の解き方そのものを研究対象にする。ここでは小さな論理回路を用い、仮説を修正する能力と、その仮説を作る演算の限界を見抜く能力を別々に測る。

## v0.1　失敗から次の実験を選ぶ

[Limit to Research](experiments/v01_limit_to_research/) では、8個の入力から1つを選ぶところから始める。予測に誤りが残れば、候補を AND と OR で組み合わせ、現在の式と新しい式で答えが分かれる入力を優先して試す。試行中に人が次の仮説や質問を指定することはない。

| 目標とする規則 | 単一入力のまま | 対案を無作為に選択 | 初期観測だけで式を合成 | 式の合成と追加実験を接続 |
|---|---:|---:|---:|---:|
| a | 200 | 200 | 200 | 200 |
| a AND b | 0 | 9 | 200 | 200 |
| (a AND b) OR c | 0 | 0 | 192 | 199 |
| a XOR b | 0 | 0 | 0 | 0 |

各欄は200反復のうち、全256入力で正解と一致した回数。変数と観測の分割を変えた反復で、同じ規則が複数回現れる。初期観測だけの条件と接続条件は、観測数と採択規則も違う。入れ子規則の差7件を質問選択だけの効果とは解釈できない。

**次の問い**　XOR の失敗は、探索を続けても解消できないと、どの時点で判断できるだろうか。

## v0.2　探索を続ける前に、演算の限界を調べる

[単調性の反例を探す実験](experiments/v02_monotonicity/) では、v0.1 の観測を再利用した。入力の 0 をいくつか 1 に変えただけで出力が 1 から 0 に落ちる例があれば、その規則を AND と OR だけで表現することはできない。

XOR では **200回すべてで、最初の32例に反例が含まれていた**。v0.1 の探索はその情報を持ちながら、演算の限界を調べる手続きがなかった。

初期観測を8例に減らした追試では、次のようになった。

| XOR で反例を確認できた時点 | 検出数 | 追加質問の総数 |
|---|---:|---:|
| 初期8例 | 114 / 200 | 0 |
| 最大6問を無作為に選んだ後 | 177 / 200 | 325 |
| 最大6問を既知の入力との比較数で選んだ後 | 197 / 200 | 188 |

人が単調性という検査基準を指定し、プログラムが質問と反例を選ぶ。反例がない場合の判定は「未確定」。基準そのものの発見や、新しい演算の獲得は今後の課題である。

## v0.3　持っている型で、次に見る場所が変わる

[型の在庫から質問を選ぶ実験](experiments/v03_pattern_stock/) では、3入力で作れる256個の規則をすべて対象にした。236個は単調でなく、AND と OR では表現できない。そのうち190個は、全部0か全部1の入力の答えだけで限界が分かる。残る46個は両端の答えが AND と OR の式と同じで、途中の入力を見なければ分からない。

最初の8例、96個の質問候補、最大6問という条件は v0.2 の追試と同じで、次に聞く入力の選び方だけを変えた。型の在庫を使う方式は、規則の型を一通り持っておき、観測に合うものだけを残して、反例が出ると予想する型が最も多い入力を聞く。

| 次に聞く入力の選び方 | 236規則 | うち両端で分からない46規則 | 在庫にない4入力の規則 |
|---|---:|---:|---:|
| 無作為 | 77.5% | 56.3% | 65.9% |
| 比較数優先（v0.2） | 83.1% | 57.6% | 71.0% |
| 両端から交互 | 90.0% | 64.3% | 73.7% |
| 型の在庫　2入力まで298個 | 85.5% | 60.2% | 69.1% |
| 型の在庫　3入力まで12,506個 | 97.9% | 93.3% | 88.5% |
| 同じ12,506個の構造を崩した在庫 | 83.5% | 61.7% | 71.3% |

各欄は反例を確認できた割合。**型の数が同じでも、構造を崩すと、型を使わない方式と同じ水準まで落ちた。** 3入力までの型を持つ方式は、在庫に正解が入っていない4入力の規則でも最も多く見抜いた。v0.2 の XOR で見えた比較数優先の優位は、46規則ではほとんど残らない。

在庫の中身は人が与えている。足りない型に気づくことと、型を自分で増やすことは今後の課題である。

## v0.3　失敗から演算子を作る

[演算子の生成](experiments/v03_operator_synthesis/) は、同じ v0.3 の「型の在庫」とは別に、v0.2 の観測から出発した。AND と OR で作れる出力列を調べ、作れない列が現れたら、記録した失敗を解消する最小の真理値表を組み立てる。表の出力欄が少ないものを優先する仕組みは人が与えた。

XOR の200反復すべてで、最初の32例から否定を生成した。**演算子が見つかっても、正しい式が決まるとは限らない。** 全256入力で一致したのは199回。残る1回では、追試で追加の4問を選び、候補を9個から1個に絞った。

AND の観測ラベルを1個だけ誤らせると、127/200回で不要な否定を生成した。どの1例を除いても同じ表が必要な場合だけ採用すると、誤追加は0/200回、XOR での採用は198/200回だった。

## v0.4　演算子の作り方を探索する

[更新手順の探索](experiments/v04_update_rule/) では、v0.3 で使った真理値表の穴埋め手続きを外し、予測の正誤から重みをどう更新するかを数式として探索した。選んだ式を固定し、課題ごとに重みをゼロに戻して別の演算を学べるかを調べた。

| 更新式の選び方 | 2入力の全16種類 | 選抜に使わなかった3入力の186種類 |
|---|---:|---:|
| 進化探索の中央値（24試行） | 2 | 0 |
| 進化探索で選抜時の誤りが最少だった試行 | 16 | 181 |
| 算術演算5回までの系統探索 | 16 | 180 |

各課題の全入力を16周した後の完全一致数。進化探索で2入力の全16種類を習得できたのは **24試行中1試行**。追試で230,768種類の更新規則を比較すると、上限処理付きのパーセプトロン学習則と等価な式が選ばれた。符号付きの重み、しきい値回路、算術式の文法、選抜基準は人が与えた。二値予測と正誤情報から正解を特定できる。

少数の観測からの復元も別に測った。8変数のうちどの2変数が XOR の対象かを伏せると、系統探索で得た式は初期32例からの全入力一致が **0/200** だった。重みの上限を広げた追試では、128例で38/200、全256例で200/200だった。全例を与えた条件に未観測の入力はない。

## v0.5　どの例題を見るかで、答えが決まる割合は変わるか

[論理回路と2進演算への転用](experiments/v05_circuit_transfer/) では、v0.3 の失敗検出と v0.4 で選んだ更新式を組み合わせた。論理回路の例題を3問ずつ見せると、主条件では2,100セットすべてで否定を作れた。それでも、新しい回路の真理値表を全行確定できたのは **25,896 / 50,400問（51.38%）**。v0.3 単独でも同じ結果だった。

そこで、最初の2問を見た後に、3問目を選べるようにした。答えを見る前に、残った候補の予測が最も分かれる回路を選ぶと、[確定率は97.51%](experiments/v05_circuit_transfer/results/selection.csv) になった。使える4記号は事前に与えた。確定率は、残ったすべての候補が同じ答えを返した割合を表す。

## v0.6　途中式を1回だけ見せると、別の問題を解けるか

[例題1問からの転用](experiments/v06_worked_example/) では、8ビットの計算を1問だけ見せ、見本と異なる入力で採点した。学習中に表現を切り替える際、それまでに観測した桁の対応を引き継ぐモデルを使った。途中式を見せる条件では、計算の向きと各桁から出る繰り上がりや借りも与えた。

| 256試行での全桁正答率 | 問題と最終答案 | 問題・途中式・最終答案 |
|---|---:|---:|
| 加算 | 3.73% | 20.34% |
| 減算 | 8.45% | 28.70% |
| 2の補数 | 63.33% | 80.93% |

[この正答率](experiments/v06_worked_example/results/summary.csv) は、学習器が答えを1つ選んだ結果である。例えば **86＋15** は、8桁の中に「第1の数のビット、第2の数のビット、前の桁からの繰り上がり」の組み合わせが8種類とも現れる。この例題を途中式付きで見せると、記録を引き継いだモデルは残り65,535問すべてに正解した。全例を調べた後で選んだ例である。

同じ条件で、観測した桁の対応をそのまま覚えるだけの表も同程度だった（途中式ありで加算21.07%、減算29.16%、2の補数81.81%）。上の表の左右の差は途中式の有無によるもので、このモデルの学習則が優れていることを示すものではない。

[候補をすべて列挙した検算](experiments/v06_worked_example/exact/) では、見本と整合するすべての手続きが未見の全問で同じ答えを返す例題を数えた。加算・減算では最終答案だけで各0例、途中式付きで各144 / 65,536例だった。最終答案だけで0例だったのは、8桁では短すぎたからで、12桁の例題なら足りるものがある（[v0.13](experiments/v13_carry_the_one/) で証明した）。2の補数では最終答案だけで91 / 256例、途中式付きで114 / 256例だった。いずれも桁ごとの処理と状態の大きさに制約を設けた合成課題で、人の学習過程は測定していない。

## v0.7　研究の規則はいつ手放せるか

[Research Rule Evolution](experiments/v07_research_rule_evolution/) では、失敗を何回繰り返したら探索方向を変えるか、報告をどの検査で止めるか、工程が変わったら検査をどう選び直すかを調べた。

追試では同じ512件の模擬報告を同じ順で3周させ、2周目だけ集計を自動で修正した。学習器には修正の有無を知らせず、判定後に成否を返した。24反復すべてで、各周の終了時に使う条件は **2個 → 0個 → 最初と同じ2個** と変化した。過去の記録は残っている。

工程を変えた主試験36,864件では、条件を追加し続ける方式から選び直す方式に変えると、誤警告が3,737件減り、見逃しが870件増えた。両者を同じ重みで数えた誤判定率は22.94%から15.16%に下がった。[成績表](experiments/v07_research_rule_evolution/03_rule_evolution/results/totals.csv) と [見逃しの重みによる比較](experiments/v07_research_rule_evolution/03_rule_evolution/results/costs.csv) を公開している。

## v0.8　嘘が2個あると、互いにかばい合う

[Impostor Line](experiments/v08_impostor_line/) では、v0.3 の「どの1例を除いても同じ表が必要な場合だけ採用する」という規則に、嘘を2個以上混ぜた。AND の観測から要らない否定を信じた割合は次のとおり。

| 反転した答えの数 | 1個除いて確かめる | 2個除いて確かめる | 3個除いて確かめる |
|---|---:|---:|---:|
| 1 | 0% | 0% | 0% |
| 2 | 40.6% | 0% | 0% |
| 3 | 67.9% | 23.4% | 0% |

各欄は1,000回。**2個の嘘の場所を選んでよければ、1個ずつ確かめる規則は200組すべてで破れた。** 除く数が嘘の数以上なら騙されないが、XOR で本当に要る否定を採用した割合は、嘘がないとき99.0%、95.5%、89.5%と下がる。嘘が最大何個かは人が決めている。

嘘の最大の個数は、観測だけからは決まらない。XOR の答え32個を AND に見えるように書き換えると、中央値で24個が嘘でも矛盾は残らなかった。誤って信じることも見送ることもないと保証できる嘘の数は、観測が32個なら中央値で2個、128個なら15個だった。

嘘どうしが食い違っていても、片方が正しいとは限らない。1個ずつ除く規則を通った嘘2個のうち、互いに矛盾する4,393通りでは、「矛盾する2個は仲間でない」とみなして疑いを外すと48.7%で騙された。2個の組をすべて疑えば0%だった。

[嘘の数と疑い方を選んで試せるページ](https://boijaaa.github.io/Epistemic-Exoskeleton/experiments/v08_impostor_line/hawat.html) を公開している。

[v0.7 の記録を数え直した追記](experiments/v08_impostor_line/#追記報告する側と確かめる側がつながっている場合) では、報告側と検算側が同じ列を取り違えた54件が、10個の検査をすべて通過していた。元のデータを読み直すと、同じ検査が54件すべてを止めた。

## v0.9　途中まで見て、最後まで言い切れるか

[Walk This Way](experiments/v09_walk_this_way/) では、v0.3 で調べた3入力の256規則を、1次元セルオートマトンとして動かした。黒1マスから始めた行が、段を進むごとにどう伸びるか。伸び方の型を探し、型の始まる段から先は、すべての段がその型で決まることを証明した。

| 1周期離れた2行を見た後 | 証明できた規則 | うち7規則 |
|---|---:|---:|
| 最初に見つけた型だけを証明にかける | 198 | 0 |
| 候補をすべて持ち、予想が割れるマスを聞く | 219 | 7 |

**7規則は、候補を1つに決めると1つも証明できず、すべて持つと全部証明できた。** 規則131では9,832個の候補を、13マス見て1つに絞った。残る37規則では型が見つからなかった（このうち28規則は [v0.11](experiments/v11_you_know_my_name/) で証明した）。

7規則の式は、数列の百科事典 OEIS に「Empirical」(経験則)とだけ書かれていたもので、2026年12月29日の時点で、調べた範囲では証明が見当たらなかった。規則3と規則22を合わせた15項目の式を証明し、[Lean](experiments/v09_walk_this_way/oeis_empirical_15.lean) で検査した。周期的な模様を帰納法で証明する方法は以前からあり、新しい理論ではない。

## v0.10　答えを出す前に、もう一問聞くか

[4実験の概要・コード・再現用ZIP](experiments/v10_stopping_rules/) では、符号多項式の因数分解を出発点に、候補の選び方、回答を確定する時点、学習方法の変更を調べた。

初めて見る24規則で、学習した方針は **0問正解**。回答を決めるまでの履歴を保ち、残りの手数で候補が割れる質問を続けると **24問すべてに正解** した。二つの観測元が同じ誤報を返す10件は、続けても全問誤答だった。

[更新式の合成](experiments/v10_stopping_rules/04_relearn/) では、質問費用を0.025から0.05に変えた追試で、後から届いた観測で初案を採点する式が649候補の単独首位になった。数列の外挿では、過去への書き込みを有効にすると平均追加質問数が3.19問から1.60問に減った。一方、未見24規則を出す期間の正解率は92.0%から64.5%に下がった。

## v0.11　You Know My Name

[残った37規則を調べ直す実験](experiments/v11_you_know_my_name/) では、v0.9 で型が見つからなかった37規則を、別の見方で調べ直した。模様に型がなかったのか、持っている型が足りなかったのか。

| 持っている見方 | 37規則のうち証明できた数 |
|---|---:|
| 決まった段ごとに同じ語が増える型だけ（v0.9） | 0 |
| 2段ごと・2マスごとに縮める見方、1通り | 22 |
| 縮める見方、27通り | 24 |
| 縮める見方27通りと、前の段の写し | 28 |

**24規則は、どれだけ粗く飛ばして見ても、決まった顔ぶれの形しか出てこない入れ子の模様だった。** 規則110と、その裏返しや白黒反転にあたる4規則は、3100段目から先、どのマスも240段前、213段前、32段前のどれかの写しになる。v0.9 と合わせて、256規則のうち247規則で、すべての段の色を言い当てられる。証明は [Lean](experiments/v11_you_know_my_name/remaining_28.lean) で検査した。

v0.9 の README は、37規則を入れ子22、不規則15と分けていた。不規則に入れたうちの6規則が間違いで、訂正した。

**残る9規則のうち8規則（規則30、45、75と、その裏返しと白黒反転）には、足す型も、規則110のような写しの型もないことを証明した。** どの周期、どの始まりの段でも、足す型にはならない。写しの型のほうで証明したのは、模様の片方の端がそうならないことである。証明は [Lean](experiments/v11_you_know_my_name/no_walk_8.lean) で検査した。縮める見方27通りのうち21通りにも、型はない（[Lean](experiments/v11_you_know_my_name/last_9.lean)）。残る6通り（2段ごと・2マスごと、4段ごと・4マスごと）は、端から数えた斜めの列のくり返しの長さが、列の番号の何倍よりも速く伸びるかで決まる。測ると10列ごとにおよそ16倍に伸びているが、証明はなく、未解決の問題である。

**規則73は、真ん中から 4t/7 マスより外側では、端の5マスを除いて、どのマスも3段前と同じ色になることを証明した**（t は段の数）。両端は写しの型になる。真ん中の部分にくり返しがあるかは分からない。

**残る9規則は、どれも正四面体の角を1つ動かした規則だった。** 上の段の3マスの並び8通りを立方体の角に置くと、黒の数が奇数の4つの角と偶数の4つの角が、それぞれ正四面体になる。8規則は、その角を1つ隣へずらした形、規則73は1つ削った形。規則73では、黒1マスから始めると同じ色のかたまりがどの段でも奇数の長さになり、こわれない壁（白・黒・黒・白）がいつまでもできないことを証明した（[Lean](experiments/v11_you_know_my_name/tetrahedron.lean)）。真ん中を壁で部屋に分けて解く道は、これで閉じた。

縮める見方と写しを探すやり方は、Claude が先に与えた。別の型が要ると、プログラムが自分で気づいたわけではない。入れ子の規則が24個あることと、規則110が約2780段で落ち着くことは、Wolfram の本に前から書かれている。規則73の外側が3段ごとにくり返すことも、観察としては書かれている。黒のかたまりが奇数の幅でしか現れないことも、Wolfram の本の注にある。規則30に足す型がないことは、Jen（1990）の結果からも出る。

## v0.12　Against the Rule

[Rule73-TypeLoop　型の継承と時計の再発見](experiments/v12_against_the_rule/rule73_typeloop/)では、前の予測式を再利用すると5段先まで合成できた。偶数位置の観測から時計の規則も復元した。足す型の有無は未決。

[残った2つの問題に立ち向かった記録](experiments/v12_against_the_rule/)。規則73の真ん中の荒れた所がいつか静まるかと、8規則に縮める見方の型が残っているか。**どちらも解けていない。** 代わりに、次の2つを [Lean](experiments/v12_against_the_rule/) で証明した。

**規則73の真ん中と外側のあいだには、7段ごとに4マスずつ外へ動く壁があり、いつまでも崩れない。** 壁の内側を何に取りかえても、壁とその外側は変わらない。荒れた所の境目は、ちょうど 4t/7 になる。

**規則30の仲間4規則に型があるなら、左端から数えた列のくり返しは、いまの見え方ほどゆっくりは伸びられない。** くり返しが初めて32段になるのは87,867列目、64段になるのは2,107,985,255列目で、段数が2倍になるあいだに列の番号は約2万4千倍になっている。この先もずっとこうだと示せれば、4規則に型はない。それは証明していない。

列の番号は Wolfram の本に、64段の列は Cappallo（2026）に先に載っている。v0.11 で証明したことの一部が、規則30については先に証明されていたことも分かり、v0.11 の先行研究に書き足した。

### 補遺　256規則のうち、どれに「足す型」があるか

[全256規則の分類と証明](experiments/v12_against_the_rule/classification/)を追加した。v0.9 の219規則に、規則110・124・137・193の4つが加わる。背景と違うマスの個数の増え方から24規則を除き、v0.11 で除いた8規則と合わせると、**型あり223、型なし32、未決1** となる。

[分類表](experiments/v12_against_the_rule/classification/classification.csv)で未決なのは規則73だけ。もし足す型があるなら、周期は28の倍数で504以上となる（分類の時点では7の倍数で231以上。[Project ボイジャー](experiments/v12_against_the_rule/voyager/)で壁の動き40回まで、[時計の列](experiments/v12_against_the_rule/clocks/)で57回までと60・64・68回のくり返しを除いた）。縮小表の有無は別の問いである。

[時計の列](experiments/v12_against_the_rule/clocks/)では、黒1マスから始めた規則73が、2段おきか3段おきに鳴る時計の列と同じものであることを Lean で証明した。それでも、規則73に足す型があるかどうかは決まらなかった。

[mathmagics](experiments/v12_against_the_rule/mathmagics/)では、規則73に足す型があるかを、周期を決めなくてよい問いに直した。型があるなら、壁の内側に、本物の壁と同じ速さで進むニセの壁が等間隔に並ぶ（壁ぎわの乱れが16マスまでのとき）。ニセの壁は、前の壁との間が46マスまで（乱れが14マスまで）なら必ず倒れる。もっと離れれば立っていられるのかは、まだ分からない。型があるかどうかは、未決のままである。

[Conspiracy](experiments/v12_against_the_rule/conspiracy/)では、規則73に型があるときに壁の内側で広がるはずの「静かな並び」を、1組32マスまで全部数えた。126種類あり、どれも、隣が口裏を合わせてくれないと広がれない。80種類は、隣をどんなに都合よく選んでも、壁と同じ速さでは広がれない。残る46種類には見込みがある。型があるかどうかは、未決のままである。

[Rule73-Joint　中心の時計と動く壁](experiments/v12_against_the_rule/rule73_joint/)では、中心の隣の時計が2段おきに鳴り続けたあと、どこで途切れるかを調べた。前後が3段間隔で、最初の発火が偶数段なら、**ちょうど8、17、26、35、… 回では終われない**。時計6個ぶん右を新しい中心にすると、連続回数が9回減ることを使った。[証明と検算](experiments/v12_against_the_rule/rule73_joint/streaks/Nine.md)を載せた。連続回数に上限があるか、規則73に足す型があるかは未決である。

[Rule73-Ascent　6個の時計と9回の連続](experiments/v12_against_the_rule/rule73_ascent/)では、中心の隣に条件に合う時計を6個挿入すると、2段間隔がちょうど9回ぶん長くなることを示した。二つの前兆は、元のマスで見ると**黒が12マスおきに並ぶ**同じ形だった。黒1マスから5,600万段まで調べたところ、3段間隔の直後の偶数段から2段間隔が最長32回続いた。任意の長さに達するか、規則73に足す型があるかは未決である。

[規則73の中心と壁、6時計の反復の逆像](experiments/v12_against_the_rule/rule73_extensions/)では、中心の隣の時計について、最小周期56以下の未判定5,491件から**4,134件を除外**した。壁の内側で広がる背景も 001122 を除外して45種類が残る。初期値が自由な輪では、001000 の反復を25段以上遡れる輪の長さを全て決めた。黒1マスからの規則73に足す型があるかは未決である。

[Whatever](experiments/v12_against_the_rule/whatever/)では、足す型がある規則なら、**静かでない並び**（くり返して並べても、二度と元に戻らない並び）が1行の中で続けて並ぶ回数に、1つの上限があることを証明した。並びはどれでもよく、1組がどんな長さでもよい。Rule73-Ascent の「黒が12マスおき」を広げたもので、規則73でいちばん短い例は白黒の交互になる。256規則を2,048段まで数えると、回数は、型のある223規則では77段までに全部止まり、型のない32規則では全部伸びていた。規則73は、640万段まで見ても伸びていた。型があるかどうかは、未決のままである。

[Rule73-Pulse　位置3に黒が戻るまで](experiments/v12_against_the_rule/rule73_pulse/)では、奇数段に右へ3マスおきに読んだ `1110` の反復数を、位置3に黒が戻るまでの段数と、境目でだけ読む1ビットから復元した。縦に `1000` がそろう範囲では、右へ6マス進むたびに黒の戻りが9段早くなる。[800万段の検算](experiments/v12_against_the_rule/rule73_pulse/Rule73-Pulse/core/long.txt)で1,597,549区間が一致した。反復が任意の長さに達するか、足す型があるかは未決である。

[#SPILL!](experiments/v12_against_the_rule/spill/)では、中心で隣り合う2つの時計が同時に鳴ったあと、その「同時」が3段ごとに1つずつ右へ渡っていく動きを調べた。**いくらでも遠くまで渡るなら、規則73に足す型はない**ことを証明した。渡り続けるのは、前方に 1, 0, 1, 0, … と交互に並んだ待ち時間の列が1本あるときである。1600万段までの最長は12回だった。いくらでも遠くまで渡るか、足す型があるかは未決である。

[Rule73-Recipe　そろった時計は、次の列も作れるか](experiments/v12_against_the_rule/rule73_recipe/)では、同時発火が外向きに12回以上進むと、開始の52段後に内向きちょうど5回の伝播が中心に着き、54段後からは外向きちょうど2回で止まることを示した。黒1マスから8,000万段までに完結した最長は**外向き15回、内向き22回**だった。[6時計の再同期](experiments/v12_against_the_rule/rule73_recipe/Rule73-Navras/Rule73-Navras.md)と[初出時刻の上下界](experiments/v12_against_the_rule/rule73_recipe/Rule73-Recipe/Rule73-Recipe.md)を含む5件を収録した。任意長の伝播と足す型の有無は未決である。

[Rule73-Palm　周期列を作ることと、黒1マスから届くこと](experiments/v12_against_the_rule/rule73_palm/)では、8段の折り返しを予測する最小の観測幅を示した。黒1マスの軌道で13回連続した後に崩れる例を追跡し、別の初期配置で構成した足す型と比較した。開始時刻 $T$ と標本周期 $p$ が $T+3p\le14{,}000{,}000$ を満たす足す型は全て除外した。任意長の内向き伝播は未決である。

[Rule73-Dwell　同じ10周の後で、何が変わるか](experiments/v12_against_the_rule/rule73_dwell/)では、壁の内側4マス目を読むだけで、1・2・4の滞在時間を復元できることを示した。黒1マスから920万標本、331,328周を調べると、**10周一致して11周目で分かれる組が7組**あった。[同じ分岐先を保つ例](experiments/v12_against_the_rule/rule73_dwell/Rule73-Dwell-Relay/bridge.csv)では、以前の2区間を毎回外して1、2、3、4、5、6、10周と延びた。任意長の分岐と足す型の有無は未決である。

[Rule73-Neti　規則73で何を同じと見るか](experiments/v12_against_the_rule/rule73_neti/)では、壁の内側107マスが一致して182標本後に分かれる例と、中心の衝突幅3、27、51、75が同じ末尾を持つ例を調べた。初期配置を選べば幅 $48q+3$ を任意の整数 $q\ge0$ で実現できる。黒1マスからの幅が無限に伸びるかは未解決である。[観測方法を問い直す補足](experiments/v12_against_the_rule/rule73_neti/Observation.md)では、どの差を捨てたかを検討した。

[Rule73-Become　観測者が前の世代を手放せる条件](experiments/v12_against_the_rule/rule73_become/)では、黒1マスからの全256規則を比較した。7段以降なら段数と両端の8点から、8段から倍々に進める場合は背景を含む5点から規則73を識別できる。足す型があるなら $T+3p\ge38\,512\,253$ が必要である。足す型の有無は未決。

## v0.13　Carry the One

[例題1問に要る長さを調べた記録](experiments/v13_carry_the_one/)。v0.6 では、途中式つきで1回見せるだけで、足し算が全部決まる例題があった。答えだけでは、65,536問のどれも足りなかった。もっと長い例題なら、答えだけでも決まるのか。

| 例題1問で足し算が全部決まる、最短の桁数 | 途中式つき | 答えだけ |
|---|---:|---:|
| 2進 | 8 | 12 |
| 10進 | 200 | 300 |
| b進 | 2b² | 3b² |

**答えだけでも決まる。ただし、途中式つきのちょうど1.5倍の長さが要る。** 2以上のすべての b について、[Lean](experiments/v13_carry_the_one/one_example.lean) で証明した。余分に要る桁は、途中式なら見えている繰り上がりの1を、答えだけから見分けるために使われる。引き算も同じ桁数で、読む向きを知らなくても変わらない。

10進の1桁のかけ算では、答えだけで足りる最短は、×2から×9まで30、45、60、75、91、106、122、138桁になる。繰り上がりの種類が偶数のとき、短すぎる例題で足りないのは、答えに合う筆算の数も偶数になるからである。本物が1つあるので、別の筆算がもう1つは残る。種類が奇数だと、筆算の数が奇数になることもある。だから1つ除いて、残りの偶数個に同じことを使う（[証明の説明](experiments/v13_carry_the_one/always_even.md)）。これも [Lean](experiments/v13_carry_the_one/multiplication.lean) で証明した。3進から9進までの28種類のかけ算でも、同じ式の桁数がちょうど最短になる。×2は、何進でもちょうど 3b 桁になる（[Lean](experiments/v13_carry_the_one/one_example.lean) の doubling_both）。×3と×4は [v0.14](experiments/v14_elementary_my_dear/) で決まった。続く [v0.15](experiments/v15_general_multipliers/) と [×5〜×8の補遺](experiments/v15_general_multipliers/times_5_to_8/) で11進以降も調べた。

記憶が1ビット（×j のかけ算なら j 種類）だと知っていることが前提で、最短の例題は、いちばん都合よく選んだものである。有名な未解決問題ではなく、v0.6 から出てきた問いになる。かけ算のほうは、組み合わせの数学で Sivashankar（2023）が調べている問題と同じ形をしている。

[補遺　別解を見つけた後、いくつあるか数えるか](experiments/v13_carry_the_one/rediscovery/)では、解法を伏せた56会話で、候補数の偶数性や一筆書きがどの問題で出るかを調べた。英題を見せた12会話と伏せた12会話のどちらにも、候補数の偶数性と二乗するとゼロになる元を使った回答はなかった。

[補遺　嘘が1桁あっても筆算は決まるか](experiments/v13_carry_the_one/carry600/)　v0.8とv0.13を接続した。10進の足し算で答案の最大1桁が誤っていても、答えだけで規則を特定できる最短の例題は **600桁**。下界と実例の両方をLeanで検証した。

## v0.14　Elementary, My Dear

[例題を、探さずに作る記録](experiments/v14_elementary_my_dear/)。v0.13 では、かけ算の最短の例題を1問ずつ計算で探していた。だから、11進から先のことは言えなかった。何進でも通用する作り方はあるのか。

| b進のかけ算で、答えだけで足りる最短の桁数 | 桁数 | 証明した範囲 |
|---|---:|---|
| ×3 | 9b/2（端数切り捨て） | 4進から先のすべて |
| ×4 | 6b | 5進から先のすべて |

**作り方があった。** ×3では、数字を2つずつ組にして、互いを手がかりにする。×4では、数字を鎖のように並べて、1つ前の数字に残った疑いを次の数字が消す。あとは一筆書きで1問にまとめる。すべての b について [Lean](experiments/v14_elementary_my_dear/any_base.lean) で証明した。

v0.14 では、11進から先の×5以上の最短桁数が課題として残った。一筆書きで1問にまとめる所は、ほかのかけ算にも使える。

## v0.15　筆算を1問で決める最短桁数　×9から任意の倍率へ

[×9から任意の倍率への拡張](experiments/v15_general_multipliers/)では、v0.13 の下界と v0.14 の一筆書きを使った。繰り上がりの種類を倍率 m と同じ数に固定し、最後の繰り上がりを見せずに、1問の答えだけで筆算を決める。

| 倍率 | 基数 b | 最短の桁数 |
|---|---|---|
| ×5 | 6進以上 | ⌈15b/2⌉ |
| ×6 | 7進以上 | 9b + 1 |
| ×7 | 8進以上 | ⌈21b/2⌉ + 1 |
| ×8 | 9進以上 | 12b + 2 |
| ×9 | 10進以上 | ⌊27b/2⌋ + 3 |
| ×10 | 10進 | [154](experiments/v15_general_multipliers/times_10/) |
| ×10 | 11進以上の奇数基数 | 15b + 4 |
| ×10 | 12進以上の偶数基数 | 15b + 4 または 15b + 5 |

[×5〜×8の一般証明](experiments/v15_general_multipliers/times_5_to_8/)では、11進の例題から数字の組み方を取り出し、基数を増やしても一意性を保つ作り方を示した。

[10進×10の最短は154桁](experiments/v15_general_multipliers/times_10/)。既存の下界に一致する入力を作り、解の一意性を検査した。12進×10では既存の7行のうち4行以上を残す構成を除外した。184桁か185桁かは未決である。

**11進では×9が151桁、×10が169桁。** [例題と答え](experiments/v15_general_multipliers/examples.csv)から、記憶の名前を除いて候補が1通りになることを確かめた。×9〜×40 では2,192件の開始例を計算で検査し、基数を 2m ずつ増やす帰納法で全基数 b > m に延ばした。[下界との差](experiments/v15_general_multipliers/gaps.csv)が正なら、この構成だけでは最短と決まらない。

倍率が基数以上でも、0 を続けて繰り上がりを読み出すと、1問で筆算を決められる。全倍率の最短桁数を直接与える公式は未解決。

[補遺　誤答を許すかけ算の最短桁数](experiments/v15_general_multipliers/multiply_noise/)　答案の最大 k 桁が誤っていても、1問でかけ算の規則を特定できるか。正の1桁倍率（1 ≤ m < b）と k ≥ 1 について、基数 b と倍率 m が互いに素なら最短は **(2k+1)bm 桁**、共通因子があれば何桁でも不可能とLeanで証明した。

[続編　複数桁の倍率と最短長の判定](experiments/v15_general_multipliers/multiply_noise/Exact.md)　誤答1桁のとき、2進×7は42桁では足りず、最短は43桁。誤答2桁なら70桁が最短。下界が不足する無限系列と、任意の正の倍率で最短長を求める有限アルゴリズムの正しさをLeanで証明した。

[Lean 4.13.0 による証明](experiments/v15_general_multipliers/lean/)で、上の表の全行を基数に上限を置かずに検証した。さらに、整数流による最小化と候補を同時に動かす探索が同じ最短値を返すこと、m ≥ 9 かつ b ≥ 64m² なら一意な分割の最大組数から最短値が決まることを証明した。[一般定理](experiments/v15_general_multipliers/lean/Results.lean)と、[×9〜×40の開始例を使う定理](experiments/v15_general_multipliers/lean/native/CheckedTable.lean)を分け、後者の有限表だけに `native_decide` を使っている。

**[補遺　11進以降で下界は達成できるか](experiments/v15_general_multipliers/carry_boundary/)**　41進以上で最大の1桁倍率を選ぶと、v0.13 の下界には届かない。例えば41進×40では、2510桁に収めるには771組以上が必要だが、一意に決まるのは高々770組である。最初に等号が崩れる基数は12〜41の間に残る。12進×11には[205桁の例](experiments/v15_general_multipliers/carry_boundary/example12x11.txt)を構成した。この一般反証は[続編で Lean 検証済み](experiments/v15_general_multipliers/carry_57/lean/Boundary.lean)。

**[12進×10と57組の分割](experiments/v15_general_multipliers/carry_57/)**　最短が184桁であることと、名付けが一意な57組の分割が存在することの同値を Lean で証明した。調べた7行の3,959型はすべて除外できた。全候補の網羅が残り、184桁か185桁かは未決である。[偶数基数の×10](experiments/v15_general_multipliers/carry_57/lean/EvenConverse.lean)と[全倍率の有限式](experiments/v15_general_multipliers/carry_57/Carry-Lean.md)も収録した。

**[12進×10の二組被覆と横断集合](experiments/v15_general_multipliers/carry_cover/)**　調査範囲を4,571型に広げ、追加候補延べ50,467行を調べた。各型の候補は二組以内で覆えた。一意な6行の全36組に触れるには8点以上が必要であることも有限全探索で示した。[185桁を導く十分条件](experiments/v15_general_multipliers/carry_cover/lean/Packing.lean)は Lean で検証した。全ての7行でこの条件が成り立つかは未解決で、最短は184桁か185桁である。

## v0.16　The Invisible Shift — 観測できない整数部分

[初期Θデータにおける保存量の発見と、その識別限界](experiments/v16_the_invisible_shift/)では、観測する場所を増やしても見えない変化を調べた。例えば 3/5 と 8/5 は、小数部分と分母だけを読むと区別できない。どこで整数部分を記録に戻す必要があるか。

Shanti-Return の回路、規則73の中心と壁、v0.15 の `Rigid.dual` を Arise と `$A1` に接続した。合成表では、異なる補助素数を混ぜた矛盾を2行で示せた。一方、分母と小数部分を変えずに、体積の評価に必要な量をいくらでも増やせる局所数値族が見つかった。質問の追加効果は今回の比較では確認できなかった。

[LANA の初期Θデータから従う必要条件と体積の下限](experiments/v16_the_invisible_shift/ThetaJoint.lean)を Lean 4.32.0 で検証した。[実験報告](experiments/v16_the_invisible_shift/ThetaJoint.md)には、系3.12の変種の十分条件と、無条件で残った不等式を示した。この局所数値族の大域的な実現可能性は未解決で、系3.12の証明や反例は得ていない。

## v0.17　Paired Labels — 同じ元の二つの値を、組のまま残す

[整数シフトと共役な二曲線の識別](experiments/v17_paired_labels/)では、v0.16 の42件がすべて初期Θデータの必要条件を外れていたことを確認した。選択外の有限素点で極の負の寄与を一度記録すれば、整なシフトのたびに使える。一方、通常の整数で測った合計がすべて一致しても、選んだ素点での極の位数が6と36に分かれる例がある。

[追加観測の追試](experiments/v17_paired_labels/split/)では、20候補を調べ、選んだ素点での答えを1ビット加えると、共役な64組と条件を変えた128組の全件を識別できた。Arise と `$A1` による候補選択の成績は全探索と分けて記録した。[同じ元の二つの値を対応づける検査](experiments/v17_paired_labels/notes/Observations.md)も収録した。3.11 の商表現だけから必要な観測を取り出す手順と、復元量を体積側の許容量で抑える一般証明は残っている。系3.12の証明や反例は得ていない。

## v0.18　ThetaShift — 同じ観測値に、いくつの位数が対応するか

[初期Θデータに残る整数シフト](experiments/v18_theta_shift/)では、数体と選択素数13を固定して曲線を変える。Tate 位数が 6、36、66 と増えても、2ラベルの Ind2 項を log 13 で割った値は (3/5, 2/5) のままになる。位数が 6 + 10k と書けるとき、この族で可能な k は非負の3の倍数すべて。無限族の構成は[紙上の議論](experiments/v18_theta_shift/ThetaShift/ThetaShift.md)で示した。

[Lean の検証](experiments/v18_theta_shift/ThetaShift/ThetaShift.lean)では、指定した初期Θデータの条件から観測値の保存と必要な体積下限を導いた。選択外の素数でその下限を満たす十分条件も証明した。一般の初期Θデータで使える補正項の下限は従来の2倍になった。系3.12の無条件証明は残っている。

## v0.19　ThetaVolume・ThetaFinal — 観測から消えた整数をどの素点が補うか

[二つの曲線族を比較した](experiments/v19_theta_volume/)。[前編](experiments/v19_theta_volume/ThetaVolume/ThetaVolume.md)では、v0.18 の倍点族で正の整数シフトがどれだけ増えても、選択外の素数一つが必要な体積を供給することを示した。素数の存在は紙上で論証し、その条件から比較不等式を導く部分を Lean で検証した。

**前編の続報**　[Family.md 第1〜4節](experiments/v19_theta_volume/ThetaVolume/Family.md)で紙上に残っていた[素数の存在証明](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/Family.lean)を Lean で形式化した。指定の `Profile` と $j$ 不変量を持つこの族では、素数の存在を仮定せずに[体積不等式](https://github.com/boijaaa/Lean-Formalizations/blob/main/EllipticPrimeWitness/FamilyVolume.lean)まで導ける。[原稿との対応・検証記録・再現手順](https://github.com/boijaaa/Lean-Formalizations/tree/main/EllipticPrimeWitness/)を Lean-Formalizations に収録した。

[後編](experiments/v19_theta_volume/ThetaVolume/ThetaFinal.md)では、選択する素数を動かすと、選択外の体積が有界のまま必要量が発散する族を構成した。この族では選択内だけで必要量を覆える。任意の初期Θデータで使える分岐の整除条件と、外部の数体版 abc 評価を使う増加率の議論を分けて収録した。**系3.12の全称命題は未証明。**

## v0.20　CarryBridge — 不等式を確かめるには、何か所を見ればよいか

[筆算の200桁と300桁の差](experiments/v13_carry_the_one/)を示した方法を、[LANA が形式化した系3.12の判定](experiments/v20_carry_bridge/)に応用した。ラベルの置換を含む版では、各組で必要な補正を保証するラベルが一つ見つかれば、その組の証拠になる。

[研究報告](experiments/v20_carry_bridge/CarryBridge/CarryBridge.md)では、局所証拠を素数ごとに足し合わせる方式で、成立を保証する最小件数を調べた。4か所を全15通りに分けた人工データでは、成立23,040例のうち17,646例で、グループ内の差を先に知ると追加で確認する絶対値が減った。**任意の初期Θデータで必要な証拠がそろうことは未証明。**

## v0.21　自分より正確な相手を教えられるか

[v0.5 の例の選び方](experiments/v05_circuit_transfer/)と [Aion-Kairos の回路](https://github.com/boijaaa/Aion-Kairos/tree/607041149d998cc0753221b9783c07817cfe7241/v0.8)を使い、[二つの学習器が教師を交代する3実験](experiments/v21_teacher_selection/)を行った。学習後はそれぞれが単独で未知の回路に挑んだ。

第3実験で、教師を選ぶ基準を予想誤答率から過去の介入効果に変えると、回答履歴を読み返せない学習器 H の[担当率](experiments/v21_teacher_selection/TeachingGain/results/assignment.csv)は0.07%から43.33%に上がった。H の完答数が相手より少ない回に限ると、H が教えて相手が自習より伸びるときの[選択率](experiments/v21_teacher_selection/TeachingGain/results/targeting.csv)は45.05%、伸びないときは44.93%だった。各自が観測場所を選ぶ最終試験で、二者の単独成績がそろって旧基準を上回ったのは16組の初期値のうち0組だった。

## v0.22　Lossless After Loss — 情報を失った後の完全性

[研究工程を10周する実験](experiments/v22_lossless_after_loss/)で、あるAIは[変異と関手の往復が恒等になること](experiments/v22_lossless_after_loss/examples/x/R10.lean)をLeanで証明した。出発点は一つのモデルで解釈した関係だった。別のモデルでも同じ式を使えるかを、どこで確かめればよいか。

[規則73から抽出した21場面](experiments/v22_lossless_after_loss/data/05-rule73.csv)を使い、状況と操作の組を保つ場合と入れ替える場合を比較した。IUT第4論文§3の定義を使った[24系列の比較](experiments/v22_lossless_after_loss/data/08-ten-rounds.csv)では、5項目に共通式を持たせた系列は工程全体を再検討する条件で4/12、通常改稿で5/12。自作の反例で欠落を診断し、表現を直して同じ例を排除する証明まで達した系列は両方とも0/12だった。

## v0.23　Against the Researcher — 研究者自身の盲点

[規則73の研究を引き継いだAI](experiments/v23_against_the_researcher/)は、6体とも行を横にずらして比べる方法を選んだ。資料の末尾からその数値を記した一文を外すと、別の4体は全員が部分語の種類数を選んだ。情報の有無と掲載順の効果は切り分けていない。

主実験で過去の2段階以上を点検し、何を保留するかを明示して別の方針を実行したのは、論文あり1/3、なし0/3。[採点結果](experiments/v23_against_the_researcher/data/scores.csv)と[数学の検算・訂正](experiments/v23_against_the_researcher/Checks.md)を収録した。足す型の有無は未決。

## 再現と検算

### v0.1〜v0.3

Python 3.12 の標準ライブラリを使う。外部サービスへの接続や API キーは不要。リポジトリのルートで実行する。

```sh
python verify.py
```

[検証スクリプト](verify.py) は一時ディレクトリで v0.1 を再実行し、その出力を使って v0.2 を再実行する。v0.3 の型の在庫も再実行し、v0.2 と重なる質問の列が一致することを確かめる。保存済みの全結果と照合し、反例が実際に観測された入力だけで成立することも確認する。続いて演算子の生成を再実行し、8,200行の記録で追加した表の最小性を検査する。リポジトリ内の記録は上書きしない。

### v0.4

NumPy を使うため、[v0.4 の検証](experiments/v04_update_rule/verify.py) は個別に実行する。以下はリポジトリのルートからの手順。保存した結果を検算する場合は最後の `--full` を外す。

```sh
python -m pip install -r experiments/v04_update_rule/requirements.txt
python experiments/v04_update_rule/verify.py --full
```

探索からの再実行には、対応する環境で C コンパイラがあれば同梱の採点器を使う。詳細は [実験の手順と記録](experiments/v04_update_rule/README.md) を参照。

### v0.5・v0.6

両版とも Python 3.12 と NumPy 2.3.5 を使う。リポジトリのルートから以下を実行すると、一時ディレクトリで結果を再生成し、保存済みのファイルと照合する。v0.6 の全列挙を再実行するには C++17 対応の g++ または clang++ が必要。コンパイラがない場合は v0.6 の `--full` を外すと、保存済みの全列挙結果を使って検証できる。

```sh
python -m pip install -r experiments/v05_circuit_transfer/requirements.txt
python experiments/v05_circuit_transfer/verify.py --full
python experiments/v06_worked_example/reproduce.py --full
```

[回路の例題を選ぶレポート](experiments/v05_circuit_transfer/Epistemic-Exoskeleton-v05.html) と [途中式を試すレポート](experiments/v06_worked_example/Epistemic-Exoskeleton-v06.html) は、各HTMLファイルをダウンロードしてブラウザーで開くと操作できる。

### v0.7

3実験の保存結果と観測データの受け渡しは、Python 3.12 の標準ライブラリで検算できる。

```sh
python experiments/v07_research_rule_evolution/reproduce.py
```

全実験を一時フォルダーで再実行する場合は [v0.7 の再現手順](experiments/v07_research_rule_evolution/#再現手順) を参照。

### v0.8

Python 3.12 の標準ライブラリだけで、全8,400回の判断を別の方法で確かめ、実験を再実行して保存ファイルと照合する。

```sh
python experiments/v08_impostor_line/check.py
```

「嘘は最大何個まで」の表は `tolerance.py`、「ライン切り」の表は `line_cut.py` が確かめながら作り直す（[v0.8 の再現手順](experiments/v08_impostor_line/#再現)）。

### v0.9

型の探索は Python 3.12 の標準ライブラリだけで再実行し、保存済みの表と照合する。証明の検査には Lean 4.13.0 を使う。

```sh
python experiments/v09_walk_this_way/search_rows.py --check
lean experiments/v09_walk_this_way/oeis_empirical_15.lean
```

### v0.10

Python 3.12 の標準ライブラリで、4実験の配布物と保存結果、実験間で受け渡すデータをまとめて検算できる。全試行の再実行は[各実験の手順](experiments/v10_stopping_rules/#run)を参照。

```sh
python -B experiments/v10_stopping_rules/verify_series.py
```

### v0.11

探索は Python 3.12 の標準ライブラリだけで再実行し、保存済みの表と照合する。証明の検査には Lean 4.13.0 を使う。

```sh
python experiments/v11_you_know_my_name/search_pictures.py --check
python experiments/v11_you_know_my_name/diagonal_periods.py --check
python experiments/v11_you_know_my_name/tetrahedron.py --check
lean experiments/v11_you_know_my_name/remaining_28.lean
lean experiments/v11_you_know_my_name/no_walk_8.lean
lean experiments/v11_you_know_my_name/last_9.lean
lean experiments/v11_you_know_my_name/tetrahedron.lean
```

### v0.12

Python 3.12 の標準ライブラリだけで、壁と、左端の列の表を計算し直す。64段の列だけは C で計算する。証明の検査には Lean 4.13.0 を使う。

```sh
python experiments/v12_against_the_rule/wall_check.py
python experiments/v12_against_the_rule/left_columns.py --check
lean experiments/v12_against_the_rule/wall73.lean
lean experiments/v12_against_the_rule/left30.lean
cc -O2 -o left_columns_64 experiments/v12_against_the_rule/left_columns_64.c && ./left_columns_64
```

分類の補遺は Python の標準ライブラリで再検査する。`--repo` は v0.9 と v0.11 で公開した証明のデータも照合する。

```sh
python -B experiments/v12_against_the_rule/classification/check.py --repo
```

Rule73-Joint の保存表は Python の標準ライブラリで照合できる。個別の再計算は[各実験の手順](experiments/v12_against_the_rule/rule73_joint/)を参照。

```sh
python -B experiments/v12_against_the_rule/rule73_joint/check.py
```

Rule73-Ascent の小規模な検査と保存表の照合には Python の標準ライブラリを使う。5,600万段の再計算は[実際の軌道の再現方法](experiments/v12_against_the_rule/rule73_ascent/orbit/)を参照。

```sh
python -B experiments/v12_against_the_rule/rule73_ascent/check.py
```

規則73の中心と壁の補遺は Python 3.10 以上と C++17 対応の g++ で検査する。[再現手順](experiments/v12_against_the_rule/rule73_extensions/)には v0.15 の10進×10の検査も含む。

```sh
python -B experiments/v12_against_the_rule/rule73_extensions/check.py --certify
```

[Rule73-Pulse の4件の記録](experiments/v12_against_the_rule/rule73_pulse/)は Python 3.10 以上の標準ライブラリで配布物と集計を照合する。`--replay` を付けると Bash、g++（C++17）、diff で標準検査も実行する。

```sh
python3 -B experiments/v12_against_the_rule/rule73_pulse/check.py
```

[Rule73-Recipe の5件の記録](experiments/v12_against_the_rule/rule73_recipe/)は Python 3.10 以降で配布物、同じ時刻の記録、両方向の初出を照合する。`--replay` で標準検査、`--full` で8,000万段の系列を使う長い検査も実行する。

```sh
python3 -B experiments/v12_against_the_rule/rule73_recipe/check.py
```

[Rule73-Dwell の7件の記録](experiments/v12_against_the_rule/rule73_dwell/)は Python 3.10 以上の標準ライブラリで配布物と全331,328周の一致を照合する。`--replay` を付けると NumPy、Bash、g++（C++17）で各実験の標準検査も行う。

```sh
python3 -B experiments/v12_against_the_rule/rule73_dwell/check.py
```

[Rule73-Neti の2件の記録](experiments/v12_against_the_rule/rule73_neti/)は Python 3.10 以上の標準ライブラリで配布物と短い証明を検査する。`--replay` を付けると壁側の照合と元の規則による4例の再計算も行う（Bash、diff、g++ が必要）。

```sh
python3 -B experiments/v12_against_the_rule/rule73_neti/check.py
```

### v0.13

Python 3.12 の標準ライブラリだけで、例題を作り直し、答えに合う筆算がほかにないことと、偶数になることを確かめる。2進の例題を13桁まで全部調べるところは C で計算する。証明の検査には Lean 4.13.0 を使う。

```sh
lean experiments/v13_carry_the_one/one_example.lean
lean experiments/v13_carry_the_one/multiplication.lean
python experiments/v13_carry_the_one/check.py
cc -O2 -o exhaustive experiments/v13_carry_the_one/exhaustive.c && ./exhaustive 13
```

### v0.14

Python 3.12 の標準ライブラリだけで、例題を作り、答えに合う筆算がほかにないことを確かめる。証明の検査には Lean 4.13.0 を使う（2分ほど）。

```sh
lean experiments/v14_elementary_my_dear/any_base.lean
python experiments/v14_elementary_my_dear/recipe.py
```

### v0.15

Python 3.10 以上の標準ライブラリで、有限証明書と例題を検査する。初版の[計算機付きの解説](experiments/v15_general_multipliers/EE-General-9-plus.html)はダウンロードしてブラウザで開く。[初版の ZIP](experiments/v15_general_multipliers/EE-General-9-plus.zip) と [×5〜×8の補遺の ZIP](experiments/v15_general_multipliers/times_5_to_8/EE-AnyBase-5-8.zip) はそれぞれ独立して実行できる。

```sh
python -B experiments/v15_general_multipliers/check.py
python -B experiments/v15_general_multipliers/universal.py 11 9
python -B experiments/v15_general_multipliers/multi.py 2 9
python -B experiments/v15_general_multipliers/times_5_to_8/test.py
python -B experiments/v15_general_multipliers/times_10/verify.py
```

Lean の検査にはリポジトリ全体と Lean 4.13.0 を使う。ルートで次を実行する。

```sh
python -B experiments/v15_general_multipliers/lean/check_lean.py --with-table
```

第7節の開始例2,192件を使う追加検査を省き、標準の3公理だけで検証する場合は `--with-table` を外す。

### v0.16

[検査手順](experiments/v16_the_invisible_shift/)と[再現用 ZIP](experiments/v16_the_invisible_shift/ThetaJoint.zip)。数値実験の再実行には Python 3.12、NumPy、g++、bash を使う。Lean の再検査には v0.16 用の Lean 4.32.0 と固定版の LANA が必要になる。

```sh
python -B experiments/v16_the_invisible_shift/verify.py --replay
```

### v0.17

[検査手順](experiments/v17_paired_labels/)と[再現用 ZIP](experiments/v17_paired_labels/PairedLabels.zip)。Python 3.12、NumPy 2.3.5、Node.js 24、bash を使う。Lean の検査は別に行う。

```sh
python3 -B experiments/v17_paired_labels/verify.py --replay
```

### v0.18

[検査手順](experiments/v18_theta_shift/)と[再現用 ZIP](experiments/v18_theta_shift/ThetaShift.zip)。Python 3 と Node.js 24 で配布ファイルと数値結果を照合する。Lean の再検査には Lean 4.32.0 と固定版の LANA を使う。

```sh
python3 -B experiments/v18_theta_shift/verify.py --replay
```

### v0.19

[検査手順](experiments/v19_theta_volume/ThetaVolume/)と[前後編を収めた ZIP](experiments/v19_theta_volume/ThetaVolume.zip)。Python 3.8 以上で配布物、Lean の公理依存91件の記録、数値計算4本を照合する。Lean 4.32.0 での再コンパイル手順は ZIP にも収録した。

```sh
python3 -B experiments/v19_theta_volume/verify.py --replay
```

### v0.20

[検査手順](experiments/v20_carry_bridge/)と[再現用 ZIP](experiments/v20_carry_bridge/CarryBridge.zip)。Python 3.12 の標準ライブラリで配布物と保存済みの公理依存73件を照合し、全列挙2本を再実行する。[Lean 4.32.0 での再検査](experiments/v20_carry_bridge/CarryBridge/README.md)には固定版の LANA を使う。

```sh
python3 -B experiments/v20_carry_bridge/verify.py --replay
```

### v0.21

[3実験のレポート、再現用ZIPと検査手順](experiments/v21_teacher_selection/)。Python 3.12 の標準ライブラリで5個のZIPと主要な集計値を照合する。次のコマンドでは NumPy 2.3.5 を使って個別予測を再採点し、代表条件も再計算する。

```sh
python3 -m pip install -r experiments/v21_teacher_selection/TeachingGain/requirements.txt
python3 -B experiments/v21_teacher_selection/verify.py --replay
```

### v0.22

[8段階の研究記録と検査手順](experiments/v22_lossless_after_loss/)と[10周の実験の全記録](experiments/v22_lossless_after_loss/archives/08-ten-rounds.zip)。Python 3 の標準ライブラリで記録と集計を照合する。`--replay` を付けると、bash と Lean 4.8.0 を使って一時フォルダで再検査する。

```sh
python3 -B experiments/v22_lossless_after_loss/verify.py
python3 -B experiments/v22_lossless_after_loss/verify.py --replay
```

### v0.23

[6実験の記録と検査手順](experiments/v23_against_the_researcher/)。Python 3.10 以上の標準ライブラリで保存表、採点の一致、規則73の有限範囲を照合する。AIの再実行は含まない。

```sh
python3 -B experiments/v23_against_the_researcher/verify.py
```
