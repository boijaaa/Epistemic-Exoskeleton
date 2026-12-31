# 選択外の負の寄与をどこまで復元できるか

2026年12月31日 ｜ PoleLedger ｜ Lean 4.32.0

**選択外の有限素点では、各極の負の寄与を一度ずつ保存すれば十分です。** どの整数シフトでも同じ値を使えます。記録から落とした極の重みの和が、そのまま対数単位の誤差になります。さらに、観測できるシフトを整数環に広げると、正の寄与の厳密な合計だけから $j$ 自体を復元でき、そこから全素点を評価できます。

系3.12への適用では、LANA の具体版に対する必要十分条件と、部分記録から使える十分条件を証明しました。無条件の不等式は残っています。

| 入手できる情報 | 確定できる量 | Lean の主な定理 |
|---|---|---|
| 選択外の各有限素点の負の部分を一度記録 | 全シフトに対する同じ局所値 | `invariant`、`pole_fixed` |
| 一部の極の値 | 過大評価と見落とした負の量の正確な関係 | `partial_upper`、`full_iff` |
| 選択外の極の位置と剰余次数だけ | 位数の整除条件と最低限の寄与 | `order_constraint`、`support_dvd` |
| 普通の整数シフトでの正の部分の合計と、選択した有理素数 | 全分母と、有理素数の重なりを除いた部分 | `whole_integer`、`recovery`、`restore` |
| 整数環の方向にも観測できる場合 | $j$ と、そこから各有限・無限素点の値 | `decode_correct`、`exact_local`、`exact_arch` |

## 1　対象とGitHubの照合

[Epistemic-Exoskeleton v0.16](https://github.com/boijaaa/Epistemic-Exoskeleton/tree/1a45e3d5c9e8c21c30cc027cbd0372e224af9e38/experiments/v16_the_invisible_shift) の `ThetaJoint.md`、`A.lean`、`Residue.lean` と、[LANA](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320) の `QPilot.lean`、`LineBundle.lean`、`FractionalIdeal.lean`、`GlobalField.lean`、`Gap.lean` の計8ファイルを照合しました。使用したファイルとGitHubのblob IDは8件すべて一致しました。ほかに [Aion-Kairos](https://github.com/boijaaa/Aion-Kairos/tree/607041149d998cc0753221b9783c07817cfe7241)、[shanti-shanti-shanti](https://github.com/boijaaa/shanti-shanti-shanti/tree/7bcab36448e04f2bb7226671614cbc92e7affc1c)、[Lean-Formalizations](https://github.com/boijaaa/Lean-Formalizations/tree/791a7be4040cbefede20700b21530d0eeb2323e4) の履歴とREADMEを確認しました。固定版を `notes/github.json` に記録しています。

前回の `NormGrid.lean` を土台にしました。今回は証明の設計者が問いを知った状態で、観測の拡張と反例の構成を行いました。Arise と `$A1` の自発的発見を測る盲検試験は行っていません。

以下で $D$ は LANA の `InitialThetaData.{0}`、$F=D.F$、$d=[F:\mathbf Q]$、$J=j(E)$、$X=$ `D.qPilot.logQ` とします。$S$ は `badPlacesOver` で定めた $F$ の有限素点の集合です。$S$ は選ばれたモジュライ体の素点の上を全部含みます。同じ有理素数の上にある別のモジュライ体の素点を含むかどうかは別に確かめます。重みは LANA の有限素点の絶対値と無限素点の重複度に合わせます。以下の和は $d$ で割る前の値です。

## 2　何を残せばよいか

$n\in\mathbf N$ とし、有限素点 $w\notin S$ の寄与を $c_w(n)=-\log|J-n|_w$、負の部分の大きさを $c_w^-(n)=\max(-c_w(n),0)$ とします。$w\in S$ では両方を0と定義します。有限素点では

$$
c_w^-(n)=\lambda_w=\max(\log|J|_w,0)\qquad (w\notin S).
$$

$|J|_w>1$ なら $|n|_w\le1$ により $|J-n|_w=|J|_w$ です。$|J|_w\le1$ なら $|J-n|_w\le1$ です。同じ計算は $n$ を任意の代数的整数 $a\in\mathcal O_F$ に替えても通ります。従って非零の記録は有限個で、選択外で $J$ が極を持つ場所と一致します。

$L=\sum_w\lambda_w$、保存した集合 $M$ に対し $K_M=\sum_{w\in M}\lambda_w$ と置きます。有限部の正の部分の和を $F^+(n)$、無限部の符号付きの和を $I(n)$ とすれば、

$$
F^+(n)-K_M+I(n)=dX+(L-K_M).
$$

従って、総額だけなら $L$ という実数一つ、または後述する整数 $e^L$ 一つがあれば足ります。素点別の内訳を保つには極の位置と重みを保持します。誤差ゼロの必要十分条件は、$M$ が選択外の極をすべて含むことです。選択外の有限素点すべてを列挙する必要はありません。

### 分数表示に依存しない評価

$J=a/b$ と書き、$a,b\in\mathcal O_F$、$b\ne0$ とします。$\mathcal L(x)=\log|N_{F/\mathbf Q}(x)|$ とし、$C$ を $a,b$ の共通因子の対数寄与とします。Lean では各有限素点で $-\log|a|_w$ と $-\log|b|_w$ の小さい方を足しています。イデアル $(a,b)$ が単項である必要はありません。

$$
F^+(n)=\mathcal L(a-nb)-C,\qquad
\mathcal L(b)=dX+C+L.
$$

したがって分子と分母に共通因子を掛けても、$\mathcal L(b)-C-L$ は変わりません。`common_shift`、`numerator`、`denominator` で検査しました。

### 場所だけ分かる場合

$w$ が選択外の極なら、$p_w$ を下の有理素数、$f_w$ を剰余次数、$m_w>0$ を $F$ 上の Tate パラメータの位数として $\lambda_w=f_wm_w\log p_w$ です。LANA の安定還元と6等分点の有理性を使って、奇数の剰余標数では $6\mid m_w$ を選択外まで延長しました。既知の極の集合 $U$ だけから

$$
\prod_{w\in U}p_w^{f_w b_w}\ \mid\ e^L,\qquad
b_w=\begin{cases}1&p_w=2,\\6&p_w\ne2.\end{cases}
$$

が従います。2の上ではここで使う保証を1にとどめています。6の倍数という条件が位数の上限を与えるわけではありません。

### 無限素点

無限素点では $I^-(n)=\sum_{v\mid\infty}m_v\log\max(1,|J-n|_v)$ です。$m_v$ は実または複素の重複度です。$H_n=\sum_v m_v\log\max(|a-nb|_v,|b|_v)$ とすると

$$
I^-(n)=H_n-\mathcal L(b),\qquad I(n)=\mathcal L(b)-\mathcal L(a-nb).
$$

$D$ を固定しても $n$ を大きくすると $I^-(n)$ は任意の上限を超え、無限部の正の部分はやがて0になります。`Arch19.eventually_large` がこの量化を検査しています。無限部を後から計算するには $J$ と埋め込みを使えます。

## 3　負の側を記録しなかった場合

### 通常の整数シフトで分かること

$T$ に相異なる自然数を $d+1$ 個選び、$A_n=\exp F^+(n)$、$D_n=\prod_{m\in T,\ m\ne n}(n-m)$ と置きます。正の部分の合計は厳密に測れるものとします。$Y=e^{dX}$、$P=e^L$ と書くと

$$
N=\sum_{n\in T}\frac{A_n}{D_n}=YP.
$$

$Y$ は選択した極のノルム積、$P$ は選択外の極のノルム積で、どちらも正整数です。平方根 $\sqrt{-1}\in F$ から全ての埋め込みが複素型になるため、ここでのノルムの符号は確定します。`exact_raw`、`selected_cast`、`ext_cast`、`whole_integer` がこの等式を証明しています。

選択した有限素点の下の有理素数の積を $B$ とし、$P$ のうち $p_w\mid B$ となる因子を重複度込みで掛けたものを $R$ と置きます。`recovery` と `restore` から

$$
G=\gcd(N,B^N)=YR,\qquad P=(N/G)R.
$$

が成り立ちます。$B^N$ は実装では $N$ を法として計算します。選択内と選択外が同じ有理素数を共有しない場合は $R=1$ となり、$P=N/G$ と復元できます。この抽出法で $G=Y$ となる必要十分条件も `recovery_iff` で証明しました。共有がある場合に総額を正確に戻すには $R$ 一つがあれば足ります。別の追加情報で $R$ を決定できる場合もあります。

### なぜ重なりが問題になるか

$\mathbf Q(i)$ 上で $\pi=3+2i$、$\bar\pi=3-2i$、$13=\pi\bar\pi$ とします。選択先は $(\pi)$ に固定します。楕円曲線 $y^2+xy=x^3+t$ に対し $b=-t(1+432t)$、$J=1/b$ です。$t=\pi^6\bar\pi^{36}$ の曲線と、$t$ を共役に替えた曲線を比べました。

| 観測 | 最初の曲線 | 共役な曲線 |
|---|---:|---:|
| $(\pi)$ の極の位数 | 6 | 36 |
| $(\bar\pi)$ の極の位数 | 36 | 6 |
| 選択先の位数を10で割った余り | 6 | 6 |
| 有理素数13からの全指数 | 42 | 42 |
| 通常の整数シフトの $A_n$ | $1-2n\operatorname{Re}b+n^2 N(b)$ | 同じ多項式 |
| $i$ を引くシフトの $A_i$ | $1+2\operatorname{Im}b+N(b)$ | $1-2\operatorname{Im}b+N(b)$ |

普通の整数を何個追加しても $A_n$ は同じです。選択外の負の総額の差は $30\log13$ です。位数36を $6+30k$ に替えると同じ理由で差は $30k\log13$ に広がります。$1\le k\le20$ の全組で多項式の係数と局所位数を整数演算で検査し、$i$ の一回の追加で全組を識別しました。これは有理整数シフトの**集計値**の限界を示す例です。素点別に添字を残した観測はもっと多くの情報を含みます。

この例では別々の共役な曲線を比較しています。ひとつの固定された曲線で極の位数が動くことはありません。初期Θデータの全条件を満たす二例を構成したという主張もしていません。

### 観測の方向を増やすと何が変わるか

ここでは、同じ $F$ の整数環、基底、選択集合が分かり、任意に指定した代数的整数 $a$ に対して

$$
A(a)=\exp\sum_{w\notin S}\max\{-\log|a-J|_w,0\}
$$

を厳密に得られると仮定します。選択先では正の部分が0なので、全有限素点で合計しても同じ値です。`Probe19.measured` により $A(a)=N\,N_{F/\mathbf Q}(a-J)$ です。最初の $N$ は通常の整数シフトで求めた正整数です。

1. 整基底 $b_1,\ldots,b_d$ を取り、$c=\prod_i b_i$、$u_i=\prod_{k\ne i} b_k=c/b_i$ とします。全ての $u_i$ は代数的整数です。
2. 各方向で $n\in T$ の値 $A(nu_i)/(N\,N_{F/\mathbf Q}(u_i))$ を計算します。有理数として補間すると、$P_i(t)=N_{F/\mathbf Q}(t-J/u_i)$ が得られます。
3. $t^{d-1}$ の係数に負号を付けると $q_i=\operatorname{Tr}_{F/\mathbf Q}((J/c)b_i)$ が得られます。
4. トレース双対基底 $b_i^\vee$ で復元します。

$$
\boxed{J=c\sum_i q_i b_i^\vee}
$$

`Probe19.fit_charpoly` と `Probe19.decode_correct` でこの復元式を証明しました。入力値を指定した有理数の表が存在することは `Probe19.available`、一致する元の一意性は `Probe19.unique`、復元した元から負の部分を得ることは `exact_local` と `exact_arch` で確認できます。

$T=\{0,\ldots,d\}$ なら、通常の方向と $d$ 本の追加方向で0を共用するため、異なるシフトは高々 $1+d+d^2$ 個です。この個数は十分条件で、最小性は主張しません。近似した対数から正しく有理数に丸められるという保証は含みません。これらの観測を3.11の抽象化後にも取得できるかという問題は残ります。

## 4　計算で確かめた範囲

| 試験 | 結果 | 実装 |
|---|---|---|
| 有理素数の共有がない場合の負の総額 | 二次600件、四次576件が全件一致 | `tests/split.py` |
| $\mathbf Q(i)$ で $J=1/b$ を復元 | 600/600。$0,1,2,i$ を使用 | `tests/split.py` |
| 13の上で二つに分かれる共役な組 | 20/20で通常の全整数シフトの多項式が一致し、$i$ で識別 | `tests/split.py` |
| $\mathbf Q(i,\sqrt2)$ の元を復元 | 576/576。21個のシフトを使用 | `tests/quartic.py` |

四次では $1,i,\sqrt2,i\sqrt2$ という代数的整数からなる有理基底を使いました。積は $-2$、トレース対の行列は対角成分 $4,-4,8,-8$ です。Lean の復元定理は数体に備わる整基底を使い、Python はこの具体的な有理基底で同じ恒等式を直接検査します。二次は曲線族、四次は代数的数の試験です。いずれも完全な初期Θデータの標本としては扱っていません。

### 補間の負係数を省くときの誤差

素点の負の寄与と補間の負の係数は別の量です。$D_i<0$ のときに $A_i$ の下界 $r_i$ だけを使い、それ以外で $A_i$ を使った補間和を $e^{K_M}$ で割った値を $U$ とします。`error_identity` と `sharp` により

$$
U=e^{L-K_M}Y+e^{-K_M}\sum_{D_i<0}\frac{A_i-r_i}{|D_i|}\ \ge Y.
$$

等号の必要十分条件は、全ての選択外の極を捕捉し、かつ全ての負係数の点で $r_i=A_i$ とすることです。二次の連続3点で負係数の項を省くと $U\le2Y$ は200/600、二進の桁数と上位1ビットを残すと600/600でした。四次の連続5点では省略で0/576、上位5ビットと桁数で576/576でした。2倍は感度試験の便宜的なしきい値です。固定ビット数だけでは一般保証がない例も `tests/capture.md` に収録しています。

## 5　系3.12に対して残る不等式

対象は [LANA の実装](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312) の `Corollary312Variant (concreteVariantData D)` です。原論文の系3.12とこの命題との同値性はここでは検証していません。

$H_{312}$ を `Scope17.ceiling312 D` とします。これは体積項 $V$ と補正項 $g$ から $2\ell(V+g)/(s-1)$ で定めた値です。`denominator_iff` と `product_iff` で、具体版は次のどちらの不等式とも同値だと証明しました。

$$
\mathcal L(b)-C-L\le dH_{312},
\qquad
G\le e^{dH_{312}}R.
$$

左の式で引く $L$ は有限素点に由来します。無限素点の負の総額は、高さから分母へ移った時点で既に取り込まれています。ここで二度引くと過小評価になります。

### 体積側にも選択外の極を使う

さらに `Bridge19` で前回の体積下界を強めました。モジュライ体での選択外の極 $v$、$p_v\ge5$ について、$\operatorname{ord}_v(J)$ を調べます。次の上から最初に該当した係数だけを使い、局所次数に応じた重みと $\log p_v$ を掛けます。

| その位数の整除条件 | 局所半径の下界に使う係数 |
|---|---:|
| 3で割り切れない | $2/3$ |
| 3で割り切れ、$\ell$ で割り切れない | $3/5$ |
| 3と $\ell$ で割り切れ、2で割り切れない | $1/2$ |
| それ以外 | 追加分0 |

$F$ 上の位数の6整除性と、$\ell$ 等分体での整除性が、下の体で足りない因子を分岐指数に強制します。ここから出る量は、先ほどの $L$ と異なる体積側の評価です。`forced`、`local_bound`、`budget_le` により、従来の下界と同じ場所で二重計上せずに組み合わせられます。

新しい判定値を $H_*=$ `Bridge19.limit D` とすると

$$
\text{前回の判定値}\le H_*\le H_{312}.
$$

従って、記録した極だけで $\mathcal L(b)-C-K_M\le dH_*$ が示せれば `via_mask` が具体版を与えます。重なる極の位置が既知なら $R$ の下限 $R_0$ を $p_w^{6f_w}$ の積で作れます。$G\le e^{dH_*}R_0$ を独立に示せれば `via_shared_min` が使えます。これらは十分条件です。

**現時点で残ったのは、復元した量の大きさを体積側の許容量と比較する一般証明です。** `Unconditional.tail` では分母の恒等式、復元定理、新たな下界などを入れて無条件の証明を試しました。`logs/Negative.log` の最後に残ったゴールは

$$
\mathcal L(b)-C-L\le dH_{312}.
$$

です。証明手続きがここで停止したことから、命題の偽や証明不能性は結論できません。

## 6　再現方法

同梱した `PoleLedger.lean` は前回までの証明を含む統合版です。新しい部分は `PoleLedger module Pole` から始まります。Lean 4.32.0 の検査で終了コード0、公開定理の依存関係の出力は従来253件と追加114件で計367件です。`sorryAx` はなく、現れた公理は `propext`、`Classical.choice`、`Quot.sound` の範囲です。未解決ゴールを含む試行はファイルを分けました。

展開先で、Python 3.10以上と標準ライブラリ、POSIX シェルを使います。

```sh
python3 -B verify.py --replay
```

ファイルのハッシュと検査記録、GitHubの照合記録を読み、数値試験3本とソースの組み立てを再実行します。`--replay` を省くと記録だけを照合します。Leanの再コンパイルとGitHubへの再接続はこのコマンドに含まれません。

Lean の別途の再検査には、LANA を次の版に固定し、その依存関係を用意します。

```sh
export TEST_DIR="$PWD"
git clone https://github.com/lana-agents/iut.git lana
cd lana
git checkout --detach 684d7466511692c69f7c5fe4e5a206d55c694320
scripts/fetch-lake-cache.sh
lake build $(awk '/^import / {print $2}' "$TEST_DIR/PoleLedger.lean")
lake env lean "$TEST_DIR/PoleLedger.lean"
```

無条件の試行を一つのファイルとして再現するには続けて次を実行します。最後のコマンドは未解決ゴールがあるため終了コード1を想定します。収録した試行ログは、先にコンパイルした `NormGrid` をインポートして追加部分と `Unconditional.tail` を読ませたものです。ファイルを結合する方法では行番号が変わります。

```sh
cat "$TEST_DIR/PoleLedger.lean" "$TEST_DIR/Unconditional.tail" > "$TEST_DIR/Trial.lean"
lake env lean "$TEST_DIR/Trial.lean"
```

数値試験の詳細は `tests/capture.md`、ソースは `tests/` と `math/`、統合手順は `join.sh`、検査記録は `logs/` にあります。転載・改変した既存の証明の出典は統合ソースのコメントと同梱ライセンスに残しました。

