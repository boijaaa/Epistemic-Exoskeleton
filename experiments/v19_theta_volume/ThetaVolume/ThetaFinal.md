# 観測から消えた整数の増加に、どの素点の対数体積が追いつくか

2026年12月31日　｜　最終検証　｜　Lean 4.32.0

**任意の初期Θデータについての系3.12の完全証明には達していません。** 一方で、前回の倍点族で見つかった仕組みを分解した結果、分岐を強制する局所法則、選択外だけでは足りない具体例、体積の増加率が追いつく範囲を区別できました。

| 問い | 得られた結論 | 検証の範囲 |
|---|---|---|
| 選択外でも分岐が強制されるか | 奇素数上の任意の極で $6\ell\mid r_vm_v$。特に $\ell\nmid m_v$ なら $\ell\mid r_v$ | Lean、任意のデータ |
| 分岐からどれだけ体積が出るか | 選択内外の極を合わせた下限と、IV版・合併版が成立する十分条件 | Lean、任意のデータ |
| 選択外だけで常に補えるか | 選択集合が動けば偽。レベル5、モジュライ体が有理数体の例で、必要額は発散し選択外の体積は有界 | 曲線族は紙上。具体例の素数性、算術入力から体積への推論は Lean |
| 全体の増加率は追いつくか | モジュライ体の次数有界で、選択した極の量 $H\to\infty$ なら、任意の固定割合 $1-\eta$ を最終的に覆う。レベル固定なら最終的に全額 | 数体版 abc を外部入力とする紙上の帰結。評価式から先の列に対する主張は Lean |
| すべてのデータで全額を覆うか | 高さが小さい候補、レベルの変動に伴う誤差、次数無制限の問題が残る | 両全称命題とも未証明 |

## 1　何を補えばよいか

[IUT III 系3.12](https://www.kurims.kyoto-u.ac.jp/~motizuki/Inter-universal%20Teichmuller%20Theory%20III.pdf#page=173) は、定理3.11の状況で許される像をまとめた正則包の対数体積を扱います。初期データの原典は [IUT I 定義3.1](https://www.kurims.kyoto-u.ac.jp/~motizuki/Inter-universal%20Teichmuller%20Theory%20I.pdf#page=61) です。今回 Lean で扱うのは [LANA 固定版](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320) の InitialThetaData と二つの具体的な比較命題です。[実装上の区別](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Concrete/Literal.lean) に従い、指定ラベルで評価する方を IV 版、全ラベルの合併を使う方を合併版と呼びます。IV 版は合併版を含意します。[初期データの構成範囲](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/NonVacuity/ThetaData.lean) と原論文の定義全体の同値性は確立していません。

$J=j(E)$、$k=\mathbb Q(J)$、$d=[k:\mathbb Q]$、$K=F(E[\ell])$ とします。$H$ は選択した極の量 logQ、$Q=H/(2\ell)$ は absLogQ です。$I$ を観測で失う整数深さの加重平均、$g$ を残る補正量とします。比較のため体積で補うべき正味の量は $N=I-Q$ です。以後の比較は対数単位で行います。

$$
\begin{gathered}
n_\ell=(\ell-1)/2,\quad L=(n_\ell+3)/2,\quad
C_\ell=\frac{(\ell-3)(\ell+4)}{6\ell(\ell+5)},\\
N=L C_\ell H-g,\qquad
V=LM+A_\infty,\quad
A_\infty=L\log\pi+\frac{L-1}2\log2,\quad
R=(A_\infty+g)/L .
\end{gathered}
$$

$M$ は有限素点の体積係数です。IV 版の目標には二つの同値な書き方があります。

$$
\boxed{N\le V\quad\Longleftrightarrow\quad C_\ell H\le M+R.}
$$

選択された素点の下の有理素数の集合を $S$ とします。$M_{\rm out}$ は $p\notin S$ の項だけを含みます。$V_{\rm out}=L M_{\rm out}+A_\infty$ として、選択外には無限素点の全額も与えます。$V_S=V-V_{\rm out}$ です。一つの有理素数の上に選択内と選択外が混在する場合、その素数の全体を $V_S$ 側に入れます。第3節の例は $k=\mathbb Q$ なので、この区別は生じません。

## 2　すべてのデータに通用する分岐の法則

$v\mid p$ を $k$ の素点、$e_v,f_v$ を絶対分岐指数と剰余次数、$z$ をその上の $K$ の素点、$r_v=e(z/v)$ とします。$m_v=-v(J)>0$ は整数正規化した極の位数です。

奇素数上で $E[6]$ の有理性と Tate 一意化から、$F$ への持ち上げで極の位数は 6 の倍数になります。さらに $K$ で $\ell$ の倍数になります。$\gcd(6,\ell)=1$ なので

$$
6\ell\mid r_vm_v,\qquad
q_v=e_v\frac{6\ell}{\gcd(6\ell,m_v)}\mid e(z).
$$

この証明には選択条件が入りません。選択された素点では $\ell\nmid m_v$ が保証され、選択外でも同じ条件を満たせば同じ分岐が生じます。一方、例えば $6\ell\mid m_v$ では、この整除性だけからは $r_v>1$ を導けません。極の位数を $6\ell$ ずつ増やしても、強制できる約数は変わりません。ここが、分岐の存在を確認するだけでは増加率が出ない理由です。

$\lambda_v=e_vf_v/d$ とし、選択された素点での $\lambda_v\log p$ の和を $P$、選択外の奇素数上で $\ell\nmid m_v$ となる極での和を $U$ とします。混在する素数でも $U$ は素点ごとに数えます。$\alpha=1-1/\ell$ と置くと、

$$
H=\sum_{v\ {\rm selected}}\lambda_v\frac{m_v}{e_v}\log p,
\qquad
\boxed{M\ge\alpha(P+U)+2\log 2.}
$$

奇素数で $\ell\mid e(z)$ なら対数殻の指数は $\alpha$ 以上になります。2の寄与は別に数えます。$6C_\ell<\alpha$ と $R>0$ を使うと、次が従います。

$$
\boxed{H\le6(P+U)\ \Longrightarrow\ N\le V.}
$$

特に全選択素点で $m_v\le6e_v$ なら十分です。逆に IV 版の違反には $H>6(P+U)$ かつどこかで $m_v>6e_v$ が必要です。これは違反例が存在するという意味ではありません。Lean では six_level、pole_index、selected_degree、floor_bound、average_six、thin_orders、necessary が対応します。

## 3　整数部分が 52 と 208 になる具体例

レベル5で次の曲線を取ります。付録Aの族の $n=17$ に当たります。

$$
\begin{gathered}
c=10063987,\quad b=32c=322047584,\quad
A=13^{261},\quad t=Ab,\quad T=t-1,\\
E_t:\ y^2=x(x-1)(x-t),\quad F=\mathbb Q(i,E_t[3]),\\
S=\{13,c,T\}.
\end{gathered}
$$

$c$ と300桁の $T$ はともに素数です。13でのラベル別の値は $261/5=52+1/5$ と $1044/5=208+4/5$ です。$c,T$ の二か所での深さはいずれも $(0,0)$ になります。

| 量 | 値または厳密な評価 |
|---|---|
| 選択した極の量 $H$ | $2(261\log13+\log(cT))$ |
| $P$ | $\log13+\log(cT)$ |
| 補うべき $N$ | $3H/20-P/2\simeq58.51977$ |
| 選択外の体積 $V_{\rm out}$ | $<20\log13\simeq51.29899$ |
| 選択内の体積 $V_S$ | $\ge2P>N$ |

$13^{261}\le cT<13^{275}$ から $N>(114/5)\log13$ となり、小数の丸めに依存せず不足が分かります。曲線の算術条件は付録A第2・3節で論証しています。**この例では全体の不等式は成立します。** 選択外だけに全額を負わせる強化が破れる例です。

### 素数性の証明

Numeral.lean で $u=2+\sqrt3$ の二つの係数を法 $T$ で繰り返し二乗法により計算し、$u^{T+1}=1$ と $u^{(T+1)/13}$ の $\sqrt3$ の係数が $T$ と互いに素であることをカーネルで検算しました。Prime.lean でこの証明書の正しさと両方の素数性を証明しました。

実際、$p\mid T$ が素数なら $p\ne2,3$ で、$\overline{\mathbb F}_p$ 内で $z^2=3$ と取れます。Frobenius は $z$ を $\pm z$ に送り、$(2+z)(2-z)=1$ です。よって $(2\pm z)^b$ の各位数は $p+1$ 以下で、同時に $13^{261}$ の約数です。もし $p+1<13^{261}$ なら両位数は $13^{260}$ の約数です。二つの符号で $u^{(T+1)/13}=1$ となり、差を取ると上の係数が $p$ で消えるため矛盾します。したがって $p\ge13^{261}-1>\sqrt{T}$ です。$c$ は試し割りを完全に検証しています。

Endgame.lean の example17 は、この素数性と体積比較を一つの結論にまとめています。曲線から EvenFive、SmallSupport、$P,H$ の二等式を構成する部分が紙上に残ります。

### 無限族へ

付録Aでは $261$ を $15n+6$ に変えて、合同条件とふるいによってすべての $n\ge123$ に適切な $b$ が存在することを示します。13の小数部分は固定、深さは $(3n+1,12n+4)$ です。選択集合は変わります。

$$
V_{\rm out}<20\log13<
\left(\frac{15n+6}{90}-\frac12\right)\log13\le N\le V_S .
$$

この族で $V_{\rm out}/N\to0$ です。各段階で13以外の選択素数が必要額を支えます。すべての場所の観測を固定した族という主張は含みません。Lean では family_result が付録の算術条件からこの評価を導きます。族の存在証明そのものは紙上です。

## 4　増加率を比較する大域評価

ここからは付録Bの数体版 abc を外部入力として使います。**この節を系3.12から abc を導くための独立な証明に使うことはできません。** 外部の証明をこの Lean プロジェクトに取り込んでいません。

$x=J/1728$、$h=h(x)$、$a=\mathcal R_k(x)+\mathcal D_k$ とします。$\mathcal R_k$ は $x,1-x$ が単元でない素点の規格化した根基、$\mathcal D_k$ は規格化した対数判別式です。定義、$0<H\le h$、different の評価は付録Bを参照してください。

### 4.1　素数の打切りをレベルに依存させない

付録Bの評価 (2) を強めます。$B_d(y)=\sum_{p\le y}(1+\lfloor\log_p d\rfloor)\log p$ とし、選択集合を取り除く費用を
$W_d(S)=\sum_{p\in S}(1+\lfloor\log_p d\rfloor)\log p$ とします。$X=M$ なら $W=0$、$X=M_{\rm out}$ なら $W=W_d(S)$ と置きます。このとき

$$
\boxed{a\le X+\left(\frac56+\frac1{6\ell}\right)h+
 B_d(6d+1)+6d+\frac12\log2+W.}\tag{A}
$$

**証明。** 小素数 $p\le6d+1$ の全寄与を付録Bと同じく $B_d(6d+1)$ に入れます。外側だけを使うときは、先に $S$ の全寄与を $W$ に入れて除きます。重複による過大評価は許されます。

残る $p$ では $k$ の different の指数は $e_v-1$ です。$q\mid e(z)$ なら、局所対数殻の指数 $\rho_v$ は $q\ne p-1$ で $1-1/q$ 以上、$q=p-1$ で $1-2/q$ 以上です。これは Wild.divisor と Wild.first_tie で、$p\mid q$ の場合も含みます。

$x$ の零点、$1-x$ の零点、極に対してそれぞれ $t=3,2,6\ell$、重複度を $m$ として $q=e_vt/\gcd(t,m)$ を取ります。すると

$$
 e_v\le e_v\rho_v+\frac mt+
 \mathbf 1_{q=p-1}\frac{e_v}{q}.
$$

適用する整除性は elliptic_indices と pole_index、不等式は contact です。根基に入らない点では $q=e_v$ で十分です。$p>6d+1$ なので余分な項が出るのは極だけです。極で $q=p-1$ なら、$q\mid6e_v\ell$ かつ $q>6d$ より $\ell\mid q$ であり、$p=c\ell+1$、$1\le c\le6d$ です。ここは tie_candidates が検証します。

余分な項に $f_v\log p/d$ を掛けて同じ $p$ の上で足すと、$\sum_{v\mid p} e_vf_v=d$ より $\log p/(p-1)$ 以下です。したがって全余分項は

$$
 \sum_{c=1}^{6d}\frac{\log(c\ell+1)}{c\ell}\le6d
$$

です。残りを付録Bと同じく高さで評価すると (A) を得ます。ここでの素点和・different・Weil 高さへの同定は紙上の証明です。

### 4.2　固定レベルで全額に到達する条件

$n\in\mathbb N$ に対する外部の評価を
$(1-u)h-K\le a$、$u=1/(n+2)$、$K=(n+1)A_d(n)/(n+2)$ と書きます。$A_d(n)$ の具体式と出典は付録Bの (4) にあります。(A) の定数項を $B$ とすると

$$
 X\ge\left(\frac{\ell-1}{6\ell}-\frac1{n+2}\right)h-B-K .
$$

$n=4\ell$ を取れば、必要な係数に対する余裕は

$$
\Delta_\ell=\frac{\ell-1}{6\ell}-\frac1{4\ell+2}-C_\ell
=\frac{6\ell^2+4\ell+14}{6\ell(\ell+5)(4\ell+2)}>0 .
$$

したがって
$$
\boxed{B+K\le\Delta_\ell h+R\ \Longrightarrow\
 N\le LX+A_\infty.}
$$

大域評価を仮定して以降のこの推論は large_height、large_exterior、exceptional_height で検証しています。$d$ が有界、$\ell$ が固定なら、全体では選択集合を自由に動かしても、十分大きな $h$ に対して IV 版と合併版が成立します。外側だけでも、$S$ を固定するか $W_d(S)=o(h)$ なら十分大きな $h$ に対して成立します。高さの閾値は非常に大きく、閾値以下の候補の検査を完了したという意味はありません。

### 4.3　レベルも動く列での増加率

$d$ が有界で $H\to\infty$ とします。レベルが動いても $X=M$ なら $B$ は一様有界です。$X=M_{\rm out}$ では $S$ 固定なら同じです。任意に $0<\eta\le1$ を指定し、$1/(n+2)<\eta/20$ となる $n$ を一つ取ります。$K$ も次数の上限だけで一様に抑えられます。そこで十分先では

$$
 B+K\le\left(\frac\eta{20}-\frac1{n+2}\right)H.
$$

$\frac{\ell-1}{6\ell}>C_\ell\ge1/20$ と $H\le h$ を使うと
$X\ge (C_\ell-\eta/20)H\ge (1-\eta)C_\ell H$ です。$g,A_\infty\ge0$ なので

$$
\boxed{\text{任意の固定した }\eta\in(0,1]\text{ について、十分先で }
 (1-\eta)N\le LX+A_\infty.}
$$

$N$ が最終的に正なら、体積を $N$ で割った比の下極限は 1 以上です。外側については $W_d(S)=o(H)$ でも同じ議論が通ります。列の一様な仮定からの導出は Endgame.lean の RateInputs、eventually_fraction、eventually_total、eventually_exact、eventually_both が扱います。$W_d(S)=o(H)$ の場合は relative_rate を各項に適用した紙上の拡張です。

全体については $H\to\infty$ を「補うべき $N\to\infty$」に替えても同じ増加率の結論が出ます。実際、ある固定割合を覆えない部分列では $V<N$ ですから、付録B (1) の計算で $\log\ell<dH/3$ です。そこで $H$ が有界な部分列があれば $\ell$ も有界となり、$N\le LC_\ell H$ の発散と矛盾します。よってその部分列で $H\to\infty$ となり、上の結論に反します。

**量化順序に注意が必要です。** 任意の固定割合に対し、その割合に応じた開始点が取れます。全割合に共通の開始点は得ていません。例えば $V_j=N_j-1,\ N_j=j$ もこの比の下極限を満たしますが、各項で1だけ足りません。この数列は論理上の説明用であり、楕円曲線由来の例ではありません。

## 5　完全証明が止まった箇所

全データに通用する下限を差し引くと IV 版に必要な残りは、正確に次です。

$$
\underbrace{C_\ell H-\{\alpha(P+U)+2\log2+R\}}_{\text{残りの必要額}}
\ \le\
\underbrace{M-\{\alpha(P+U)+2\log2\}}_{\text{他の分岐などによる追加の体積係数}} .
$$

右辺の非負性と上式が IV 版と同値なことは leftover が証明します。左辺が正のとき、右辺にその額が必ず生じることは未証明です。合併版もラベルごとの深さの最小値を用いて別途試行しました。[Final.tail](Final.tail) の二つの全称命題は最終の不等式で止まりました。自動証明の失敗は、証明不能性や反例の存在を意味しません。

後編で追加した4モジュールはすべて直接コンパイルしました。ThetaFinal.lean で44件、Numeral.lean で2件、Prime.lean で2件、Endgame.lean で6件、計54件の公理依存を記録しています。うち数値証明書2件は無公理、残りは標準公理の範囲です。条件付き定理の前提は型に明記されており、公理依存の検査だけで前提が満たされたことにはなりません。ZIP に依存コード、コンパイル記録、検算プログラム、未完の試行を収めました。

---

以下の付録は個別に読めるよう、それぞれ記号を定義し直しています。付録Aの $M,R,h$ はパラメータから作る整数で、本文の有限体積係数・補正項・高さとは異なります。



## 付録A　選択外の体積だけでは整数部分を補えない Legendre 族

### 主張と範囲

LANA の `InitialThetaData` のもとで、次の三つが同時に起こる無限族を構成します。

1. 13 での二つの Ind2 項は固定され、観測から落ちる整数の深さは発散します。
2. `VBad` に入らない有限素点と無限素点の体積の和は一様有界ですが、比較に必要な体積は正の無限大に発散します。
3. `VBad` に入る素点の体積だけで具体版の比較不等式が成立します。

したがって「必要な体積が常に選択外だけから出る」という強化は成り立ちません。この族は系 3.12 の反例ではありません。ここで「選択外」は **13 以外** とも、既存の下限を超えた **余剰部分** とも異なります。選択集合自体が動き、13 以外の選択素数も寄与します。全素点の観測が同一という主張はしません。

以下は [LANA 固定版](https://github.com/lana-agents/iut/tree/684d7466511692c69f7c5fe4e5a206d55c694320) と `PoleLedger.lean`、`ThetaShift.lean` の定義および補題を使う紙上の証明です。`Legendre.py` は有限計算を検証します。族全体の Lean 化や、原論文の初期 Θ データと LANA のレコードモデルとの完全な同値性は主張しません。

### 1　パラメータ

$n\ge0$ を整数として

$$
h=3n+1,\qquad w=5h+1=15n+6,\qquad A=13^w,\qquad t=Ab
$$

とします。正整数 $b$ に次の条件を課します。

$$
t\equiv32\pmod{64},\quad t\equiv2\pmod{3\cdot5\cdot7\cdot11},
\quad b\equiv1\pmod{13}.
$$

$b/32$ は平方因子を持たず、$t-1$ は素数の 5 乗で割り切れないものとします。次の量を使います。

$$
M=(b/32)(t-1),\qquad R=\operatorname{rad} M=\prod_{p\mid M}p,\qquad
S=\{13\}\cup\{p:p\mid M\}.
$$

$b/32$ と $t-1$ は互いに素です。$M$ の素因数はすべて 17 以上で、各指数は 1 から 4 の間にあります。従って $M\le R^4$ であり、$b\ge32$ から $M\ge A$ です。$S$ を選択集合にします。

#### 小さい $b$ の存在

**すべての十分大きい $n$ について $b\le A^{2/9}$ とできます。** これが全体の必要額を発散させる鍵です。

$B=A^{2/9}$、$Y=A^{3/14}$ と置きます。合同条件は中国剰余定理によって法 $L=64\cdot3\cdot5\cdot7\cdot11\cdot13=960960$ の一つの剰余類を定めます。$1\le b\le B$ に候補が $B/L+O(1)$ 個あります。

- $p^2\mid b/32$ となる $p\ge17$ は $p\le\sqrt B$ です。各 $p$ で除く個数は高々 $B/(Lp^2)+1$ です。
- $p^5\mid Ab-1$ となる $17\le p\le Y$ で除く個数は各 $p$ について高々 $B/(Lp^5)+1$ です。
- $p>Y$ で $Ab-1=c p^5$ なら $1\le c<AB/Y^5=B A^{-1/14}$ です。$c$ は 13 と互いに素で、$p^5\equiv-c^{-1}\pmod A$ です。$5$ と $\varphi(13^w)=12\cdot13^{w-1}$ は互いに素なので、法 $A$ の単元群で 5 乗は全単射です。$p<(AB)^{1/5}<A$ ですから、各 $c$ に対し $p$ は高々一つで、$b$ も決まります。

最初の二項の主要部分の和は

$$
\frac B L\sum_{p\ge17}(p^{-2}+p^{-5})
\le\frac{2B}{L}\sum_{j=17}^\infty j^{-2}
\le\frac{B}{8L}.
$$

誤差と最後の項は $O(\sqrt B+Y+B A^{-1/14})=o(B)$ です。実際、残る候補数は少なくとも

$$
B\left(\frac{7}{8L}-B^{-1}-B^{-1/2}-A^{-1/126}-A^{-1/14}\right)
$$

です。$n\ge123$ なら $w\ge1851>14\cdot126$ なので、括弧内は $7/(8L)-4\cdot13^{-14}>0$ より大きくなります。

**平方因子をさらに除く場合。** $n$ を一つ固定し、$b$ の上限を独立な変数 $X\to\infty$ とすれば、$t-1$ も平方因子を持たない $b$ が無限個あります。上の二つ目の条件を $p^2\mid Ab-1$ に替え、$p\le\sqrt{AX}$ まで数えます。主要部分は同じ上限 $X/(8L)$ に入り、誤差は $O_A(\sqrt X)$ です。この選択でも以下の局所計算と比較不等式は成立します。必要額の発散には最初の選択を使います。

### 2　楕円曲線と大域条件

$$
E_t:y^2=x(x-1)(x-t),\quad
\Delta=16t^2(t-1)^2,\quad c_4=16(t^2-t+1),\quad
J=256\frac{(t^2-t+1)^3}{t^2(t-1)^2}.
$$

$F=\mathbb Q(i,E_t[3])=\mathbb Q(i,E_t[6])$、$\ell=5$、$K=F(E_t[5])$ と取ります。2 等分点は元から有理です。$F_{\rm mod}=\mathbb Q(J)=\mathbb Q$ で、$F/\mathbb Q$ はガロアです。その次数は $2|\mathrm{GL}_2(\mathbb F_3)|=96$ の約数で 5 と互いに素です。

奇素数では $p\mid t(t-1)$ のときに限り乗法還元を持ちます。そのとき $c_4$ は単元で、特異点の接線の傾きは $p\mid t$ なら $\pm i$、$p\mid t-1$ なら $\pm1$ です。従って $F$ 上で分裂乗法還元となります。その他の奇素数では良い還元です。特に 3 と 5 は良い還元です。

2 の上では $X=-x,\ Y=iy$ によって $Y^2=X^3+(1+t)X^2+tX$ となります。さらに $X=4u,\ Y=8v+4u$ と置くと

$$
v^2+uv=u^3+(t/4)u^2+(t/16)u .
$$

$v_2(t)=5$ なので整モデルであり、還元は $v^2+uv=u^3$ です。接線 $v=0,\ v=u$ は異なり、分裂乗法還元です。この変数変換は $F$ 上で書かれています。

これで $F$ は $\sqrt{-1}$ を含み、半安定還元、6 等分点の有理性、および選択集合 $S$ の非空性・奇数性・その上の全素点での乗法還元が揃います。これは [GlobalField.lean](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/GlobalField.lean) の `IsInitialThetaGlobalData` に対応します。

### 3　選択素点での分岐と 5 等分点表現

$p\in S$ で $a_p=v_p(t(t-1))$ と書きます。$a_{13}=w$、他では $a_p\in\{1,2,3,4\}$ です。$-v_p(J)=2a_p$ であり、Tate パラメータ $q$ の付値も $2a_p$ です。$\mathbb Q_p(i)/\mathbb Q_p$ は非分岐または自明です。Tate 一意化により、$\mathbb Q_p(i)$ 上の $m$ 等分体は $m=3,15$ について $\mu_m$ と $q^{1/m}$ を添加して得られます。実際、等分点は $\mu_m$ と $q^{1/m}$ の類で生成され、それらの類が固定されると代表元も付値から固定されます。

$p\nmid m$ なので単元の $m$ 乗根と $\mu_m$ は非分岐拡大で得られます。よって分岐指数は $m/\gcd(m,2a_p)$ です。これは $q^{1/m}$ の付値から得る下限と、非分岐拡大の後で $p^{1/(m/\gcd(m,2a_p))}$ を添加して得る上限が一致するためです。絶対分岐指数は従って

$$
e_F(p)=\frac3{\gcd(3,2a_p)},\qquad
e_K(p)=\frac{15}{\gcd(15,2a_p)}=5e_F(p).
$$

特に 13 では $(e_F,e_K)=(1,5)$ です。他の選択素数でも $e_K\le15\le p-2$ です。$F$ 上の整数正規化で $q$ の位数は $2a_pe_F(p)$ であり、すべて 5 と互いに素です。

13 の局所体は同型を保てます。$q=J^{-1}+O(J^{-2})$ なので $q/13^{2w}\equiv b^2/256\equiv3\bmod13$ です。$2w=30n+12$ であり、$1+13\mathbb Z_{13}$ の各元は Hensel の補題によって 15 乗です。従って $q$ の 15 乗類は $3\cdot13^{12}$ に固定されます。

次に $\mathbb Q$ 上の 5 等分点表現を見ます。3 で $E$ は $y^2=x^3-x$ に還元され、無限遠点を含めて点数は 4 です。Frobenius の特性多項式は $T^2+3$ で、その判別式 $-12\equiv3\bmod5$ は平方非剰余です。従ってこの表現は $\mathbb F_5$ 上既約です。

13 では $5\nmid 2w$ です。Tate 一意化で慣性群は $\mu_5$ を固定し、$q^{1/5}$ に対して非自明に作用するため、像に非自明な transvection が入ります。その固定直線を別の直線に送る元が既約性から存在します。この元による共役と元の transvection は、二つの直線を基底に取るとそれぞれ上・下三角の基本行列を冪によってすべて与えます。従って像は $\mathrm{SL}_2(\mathbb F_5)$ を含みます。$F$ への制限後の像は正規部分群で、商の位数は $[F:\mathbb Q]$ を割ります。商に位数 5 の元はないため、この二つの transvection は制限後の像にも入ります。

5 等分点に基底を選び、その作用を表現に取ります。核は有限拡大を固定する開部分群です。$S$ には 5 が入らないので、これで [AdmissiblePrime.lean](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/AdmissiblePrime.lean) の各条件が揃います。$J$ は 13 に極を持ち、[例外の 4 値](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/NonVacuity/ThetaData.lean) はすべて 13 で整です。従って `Iut.Shift20.complete` の入力条件が満たされます。この構成は `tateFamilyOfTorsion` と [Anabelian/Existence.lean](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Anabelian/Existence.lean) の `orbicurveData`、`localThetaData` を使い、レベル 5 に適用できます。$\ell\ge7$ を要求する別の構成 `EllipticCurveData.thetaData` は使いません。

### 4　整数の深さと補正量

$Q=$ `D.qPilot.absLogQ`、$\bar m=$ `meanDepth D`、$\bar g=$ `gap D`、$V=$ `logVol D (hullOf D (vcI D))` と書きます。$Q$ は $2\ell=10$ で割った後の値です。選択素点の $q$ 位数 $2a_pe_F(p)$ を各 $p$ で重み付き平均すると $2a_p$ になるので

$$
Q=\frac{\log A+\log M}{5}.
$$

実際、各 $p$ での重みは各 $v\mid p$ の剰余次数を $[F:\mathbb Q]$ で割ったもので、$\sum_{v\mid p}e_v f_v=[F:\mathbb Q]$ を使います。

選択素数では `EE.rate_eq` と `WallEquiv.rootDepth_eq_floor` により、ラベル $j=1,2$ の深さは $\lfloor j^2a_p/5\rfloor$ です。床関数の条件 $e_K\le p-2$ はすでに確認しました。`ind2Term_exact` で、その小数部分に $\log p$ を掛けたものが Ind2 項になります。

| 場所 | $a_p$ | $e_F$ | $e_K$ | 二つの深さ | 二つの小数部分 |
|---|---:|---:|---:|---|---|
| 13 | $5h+1$ | 1 | 5 | $(h,4h)$ | $(1/5,4/5)$ |
| $p\mid M$ | 1 | 3 | 15 | $(0,0)$ | $(1/5,4/5)$ |
| $p\mid M$ | 2 | 3 | 15 | $(0,1)$ | $(2/5,3/5)$ |
| $p\mid M$ | 3 | 1 | 5 | $(0,2)$ | $(3/5,2/5)$ |
| $p\mid M$ | 4 | 3 | 15 | $(0,3)$ | $(4/5,1/5)$ |

選択外の深さと補正量は零です。従って

$$
\bar g=\frac12\log(13R),\qquad
\bar m=\frac{5h}{2}\log13+\frac12\log(M/R)=\frac52Q-\bar g.
$$

`WallEquiv.variant_iff_depth` と `BlindB.variant_iff` により LANA の具体版の比較不等式は

$$
V\ge\bar m-Q\quad\Longleftrightarrow\quad V+\bar g\ge\frac32 Q
$$

と書けます。第 1 節の小さい $b$ を使うと $M<Ab^2\le A^{13/9}$ であり、

$$
\bar m-Q
\ge \frac3{10}\log A-\frac12\log13-\frac15\log M
\ge \frac1{90}\log A-\frac12\log13
\ \longrightarrow\ +\infty .
$$

13 の深さだけを使って全体の $Q$ を差し引いた段階でも発散します。

### 5　選択外の体積の一様上界

$V=V_S+V_{\rm out}$ と分け、$V_S$ は $p\in S$ の有限寄与、$V_{\rm out}$ にはそれ以外の有限寄与と無限素点を含めます。`BlindB.packet_factor`、`volume_split` と $\mathbb Q(J)=\mathbb Q$ から、各 $p$ の寄与は $(5/2)\rho_p\log p$ です。$\rho_p$ は選択リフトの局所体における [log-shell](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Concrete/LocalConstruct/LocalLogShell.lean) の半径です。ここでは $v_p(p)=1$ とし、零を除く $(2p)^{-1}\log(1+x)$、$v_p(x)>0$ の $-v_p$ の最大値を取ります。

$p\notin S\cup\{2,3,5\}$ では良い還元で、3 等分点と 5 等分点の拡大も $i$ の添加も非分岐です。奇数・非分岐なので $\rho_p=0$ です。残る 3 素数での $e=e_K(p)$ の上限は

- 2 では $e\le30$ です。$\mathbb Q_2(i)$ 上の分裂乗法還元に Tate 一意化を適用し、15 等分体での分岐指数が 15 以下であることを使います。
- 3 では $e\le48$、5 では $e\le480$ です。良い還元と素数に互いに素な次数の等分点の非分岐性から、それぞれ 3 等分体と 5 等分体の次数だけで上から抑えられます。

$e\le p^d$ とすると $\rho_p\le 1+v_p(2)+d$ です。実際、対数級数の第 $i$ 項の付値は $i/e-v_p(i)$ 以上です。$k=v_p(i)\le d$ ならこれは $-d$ 以上で、$k>d$ でも $i/e\ge p^{k-d}\ge k-d$ から同じ下限が従います。従って $(\rho_2,\rho_3,\rho_5)\le(7,5,5)$ と成分ごとに評価できます。`BlindB.arch_bounds` も合わせて

$$
0\le V_{\rm out}\le
\frac52\left(7\log2+5\log3+5\log5+\log(\sqrt2\pi)\right).
$$

この上限は $n,b$ に依存しません。さらに $\sqrt2\pi<6$ と $2^7 3^5 5^5\cdot6<13^8$ から、$V_{\rm out}<20\log13$ です。従って **$n\ge123$ のすべてについて** 第 1 節の小さい $b$ が存在し、そのような $b$ では必ず

$$
V_{\rm out}<20\log13<\left(\frac w{90}-\frac12\right)\log13\le\bar m-Q
$$

となります。

### 6　全体の不等式は成立する

$p\in S$ は奇数で $e=e_K(p)\le p-2$ です。$v_p(x)\ge1/e>1/(p-1)$ では $v_p(\log(1+x))=v_p(x)$ です。これは $i\ge2$ で $v_p(i)\le(i-1)/(p-1)$ より第 1 項が一意に最小の付値を取るためです。一様化元で等号が達成され、$\rho_p=1-1/e\ge4/5$ です。

従って $V_S\ge2\log(13R)$ です。$M\le R^4$ と $A\le M$ を使えば

$$
V_S+\bar g\ge\frac52\log(13R)
\ge\frac58\log M
>\frac35\log M
\ge\frac3{10}(\log A+\log M)=\frac32 Q.
$$

これで $V_S$ だけで必要額を補えることが示されました。`Iut.Shift20.to_literal` で同じ実装の合併版にも十分条件として移せます。一般の場合に選択内外を合わせた体積が必ず十分かどうかは残ります。

### 有限計算と参照

`python3 Legendre.py` は 3 での点数、分岐指数から得る深さと小数部分、次の四例の合同条件と因数分解を検算します。$t-1$ は各例で素数です。大きな素数の判定には $p-1$ の全素因数と乗法位数の証明書を再帰的に照合します。$n\ge123$ で小さい $b$ の存在を保証するのは第 1 節の数え上げです。

| $n$ | $b$ | 13 の深さ | $b^9\le A^2$ |
|---:|---:|---|---|
| 0 | 4304288 | $(1,4)$ | いいえ |
| 1 | 12618464 | $(4,16)$ | いいえ |
| 2 | 54658592 | $(7,28)$ | はい |
| 3 | 23381216 | $(10,40)$ | はい |

使用した楕円曲線の標準結果は Silverman, *The Arithmetic of Elliptic Curves*, 第 2 版の [V.2.3.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=159)（Frobenius）、[VII.4.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=211)（良い還元での非分岐性）、[C.14.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=456)（Tate 一意化）です。


## 付録B　モジュライ体の次数が有界なときの 3.12 の例外

### 結論と証明範囲

LANA の初期 Θ データを動かし、$J=j(E)$、$k=\mathbb Q(J)$、$d=[k:\mathbb Q]$ とします。レベル $\ell$ は 5 以上の素数です。`ThetaVolume.lean` と同じ IV 版を扱います。

**数体上の abc 評価を外部入力にすると、$d$ が有界で $\ell$ が固定された範囲で、IV 版に違反し得る $J$ は有限個です。** 体 $F$ の固定、曲線の族の指定、不良素点の選び方の制限は要りません。さらに $0<\delta<1$ を固定すると、選択した極の量が $h(J/1728)$ の $1-\delta$ 倍以下の場合、レベルも動かして違反し得る組 $(J,\ell)$ は有限個です。

以下の第 2 節の評価は abc を使いません。第 3 節以降の高さ上限は外部の数体版 abc を用いる紙上の帰結です。外部の Lean プロジェクトの検証報告と命題を参照し、外部定理と本プロジェクトの初期データを接続する Lean 証明は含んでいません。有限個の例外候補の排除、3.12 の全称証明、3.12 から abc への独立な証明はいずれも残ります。

### 1　高さ・極・体積

$x=J/1728$ とし、$h=h(x)$ を絶対対数 Weil 高さ、$H=$ `D.qPilot.logQ` とします。選択された極があるので $J$ は $0,1728$ のいずれとも異なります。有限素点 $v\mid p$ の付値 $v(\cdot)$ は一様化元で 1 とし、絶対分岐指数を $e_v$、剰余次数を $f_v$、$b_v=f_v\log p/d$ とします。すると

$$
H=\sum_{v\in V_{\rm mod}^{\rm bad}} b_v\,(-v(J)),
\qquad 0<H\le h.
$$

実際、$F$ の上の素点 $w\mid v$ での Tate の位数は $-w(J)=-e(w/v)v(J)$ です。$v$ 上のすべての $w$ が選択され、$\sum_{w\mid v} e(w/v)f(w/v)=[F:k]$ で正規化が消えます。$1728$ は整なので $-v(x)\ge -v(J)$ です。

$K=F(E[\ell])$、切断が選ぶ $K$ の素点を $z(v)$、その $k$ 上の相対分岐指数を $r_v$、対数殻の指数を $\rho_v$ とします。$z(v)$ の絶対分岐指数は $e_v r_v$ です。有限素点の体積係数は

$$
 M=\sum_v b_v e_v\rho_v.
$$

`Global21.exact_criterion`、`C_eq`、`R_lower`、`level_bound` より、IV 版は

$$
 C_\ell H\le M+R,\qquad
 C_\ell=\frac{(\ell-3)(\ell+4)}{6\ell(\ell+5)}<\frac16,\qquad R>\log\pi
$$

と同値で、常に $\log\ell<2dM$ です。特に違反した場合は

$$
 \log\ell<2dM<\frac{dh}{3}. \tag{1}
$$

### 2　判別式を含む局所評価

次の二つを定義します。

$$
 \mathcal R_k(x)=\sum_{\substack{v\ {\rm finite}\\v(x)\ne0\ {\rm or}\ v(1-x)\ne0}} b_v,
 \qquad
 \mathcal D_k=\frac{\log|\operatorname{disc}(k)|}{d}.
$$

$X\ge d$ に対して $B_d(X)=\sum_{p\le X}(1+\lfloor\log_p d\rfloor)\log p$ と置きます。ここで $p$ についての和は有理素数だけを走ります。任意のデータで次が成立します。

$$
\boxed{\mathcal R_k(x)+\mathcal D_k
 \le M+\left(\frac56+\frac1{6\ell}\right)h
       +\frac12\log2+B_d(6d\ell+1).} \tag{2}
$$

判別式を捨てずに同時に評価することが、$k$ が動いても次数だけで定数を抑えられる理由です。

**小さい素数。** $k_v/\mathbb Q_p$ の different の指数を $a_v$ とすると、$\mathcal D_k=\sum_v b_v a_v$ で、

$$
 e_v-1\le a_v\le e_v-1+e_v v_p(e_v).
$$

したがって $p\le X$ における $\mathcal R_k(x)+\mathcal D_k$ の総寄与は $B_d(X)$ 以下です。実際、各素点で根基の指示関数を最大の 1 としても、$a_v+1\le e_v(1+\lfloor\log_p d\rfloor)$ となり、$\sum_{v\mid p}e_vf_v=d$ です。$p>X$ では $a_v=e_v-1$ です。

**大きい素数。** $X=6d\ell+1$、$p>X$ とします。$q\mid e_v r_v$ かつ $1\le q\le 6d\ell$ なら `Scout18.radius_of_dvd` より $\rho_v\ge 1-1/q$ です。$p$ は 2 でも 3 でもないので、次の四つの場合が尽くします。表で $\chi_v$ は根基に入るとき 1、それ以外で 0 です。

| 条件 | $r_v$ の制約 | $a_v+\chi_v-e_v\rho_v$ の上限 |
|---|---|---|
| $v(x)=v(1-x)=0$ | 特になし | $0$ |
| $v(x)=m>0$ | $3\mid r_vm$ | $m/3$ |
| $v(1-x)=m>0$ | $2\mid r_vm$ | $m/2$ |
| $v(x)=-m<0$ | $6\ell\mid r_vm$ | $m/(6\ell)$ |

第 1 行は $q=e_v$ を取ります。ほかの行では対応する数を $t=3,2,6\ell$ として $q=e_vt/\gcd(t,m)$ と置きます。$t\mid r_vm$ なので $q\mid e_vr_v$ です。$a_v+\chi_v=e_v$ ですから

$$
 a_v+\chi_v-e_v\rho_v\le e_v/q
 =\gcd(t,m)/t\le m/t.
$$

第 2、3 行は $J$ が整である全素点における安定還元と $J=c_4^3/\Delta$、$J-1728=c_6^2/\Delta$ によります。`Scout18.theta_divisibilities` を $w=z(v)|_F$ に適用し、相対分岐指数を掛けます。第 4 行は選択していない極も含みます。`Bridge19.six` は $6\mid e(w/v)m$、`Bridge19.ell` は $\ell\mid e(z(v)/w)e(w/v)m$ を与えます。$\gcd(6,\ell)=1$ なので主張が従います。

表の各行に $b_v$ を掛けて足します。$x$ の零点の重複度の和と極の重複度の和はそれぞれ規格化後に $h$ 以下です。前者には積公式 $h(1/x)=h(x)$ を使います。$1-x$ の零点の和は $h(1-x)\le h+\log2$ 以下です。小さい素数での $\rho_v\ge0$ も使うと (2) が得られます。

**レベルに一様な別の評価。** 次の式では素数の打切りが $d$ だけで決まります。

$$
\boxed{\mathcal R_k(x)+\mathcal D_k
 \le M+\left(\frac56+\frac d\ell\right)h
       +\frac12\log2+B_d(3d+1).} \tag{3}
$$

実際、$X=3d+1$ でも表の最初の 3 行は通ります。極で $\ell\nmid m$ なら $\ell\mid r_v$ なので `Local21.credit` から $\rho_v\ge 1-1/\ell$ です。従って $e_v(1-\rho_v)\le d/\ell\le dm/\ell$ です。$\ell\mid m$ なら $m\ge\ell$ なので $\rho_v\ge0$ だけで $e_v(1-\rho_v)\le d\le dm/\ell$ です。これで (3) も示せました。

### 3　外部の数体版 abc を適用した高さ上限

外部入力を正確に書くと、$n\in\mathbb N$ ごとに

$$
 h\le\left(1+\frac1{n+1}\right)(\mathcal R_k(x)+\mathcal D_k)+A_d(n),
\qquad
 A_d(n)=2^{\,2^{\,((d+3)!)^{160}(n+2)^2}}. \tag{4}
$$

これは末尾の公開命題 `Arithmetic.FixedDegree.SharpInequalityFixedDegree` に $k,x$ を代入した式です。$A_d(n)$ は極めて大きいので、以下は候補を実際に列挙したという主張を含みません。

(2) と (4) を組み合わせて

$$
 M\ \ge\
 \left(\frac{\ell-1}{6\ell}-\frac1{n+2}\right)h
 - B_d(6d\ell+1)-\frac12\log2-\frac{n+1}{n+2}A_d(n). \tag{5}
$$

ここで必要係数との差は

$$
 \frac{\ell-1}{6\ell}-C_\ell
 =\frac{3\ell+7}{6\ell(\ell+5)}.
$$

$n=4\ell$ と選べば
$\Delta_\ell=(3\ell+7)/(6\ell(\ell+5))-1/(4\ell+2)>0$
です。通分した分子は $6\ell^2+4\ell+14$ です。$H\le h$、$R>0$ なので、IV 版に違反するなら必ず

$$
\boxed{
 h<
 \frac{B_d(6d\ell+1)+\frac12\log2+
       \frac{4\ell+1}{4\ell+2}A_d(4\ell)}
      {\Delta_\ell}.} \tag{6}
$$

$d$ が有界で $\ell$ が固定なら、Northcott の定理で該当する $x$ は有限個です。$J=1728x$ も有限個です。各 $J$ の上にあるデータ自体の個数については結論しません。

### 4　レベルも動かす場合

$0<\delta<1$ とし $H\le(1-\delta)h$ と仮定します。$n=\lceil24/\delta\rceil$ を固定し、$\ell\ge 24d/\delta$ とします。(3) と (4) により

$$
 M\ge \left(\frac16-\frac{\delta}{12}\right)h
 - B_d(3d+1)-\frac12\log2-\frac{n+1}{n+2}A_d(n).
$$

他方、違反時には $M<C_\ell H\le (1-\delta)h/6$ です。従って

$$
 h<\frac{12}{\delta}
 \left(B_d(3d+1)+\frac12\log2+\frac{n+1}{n+2}A_d(n)\right).
$$

$\ell<24d/\delta$ の有限個のレベルには (6) を使えます。$d$ が有界なら、この二つの上限と (1) から、違反し得る組 $(J,\ell)$ は有限個です。

したがって、もし次数有界で相異なる組からなる違反例の無限列があれば、必ず

$$
 h\longrightarrow\infty,\qquad
 \ell\longrightarrow\infty,\qquad
 H/h\longrightarrow1,\qquad
 M/h\longrightarrow1/6
$$

が同時に起こります。最後の極限の下側は (3)、(4) で $n$ を固定して下極限を取り、次に $n$ を大きくして得られます。上側には (1) の $M<h/6$ を使います。選択された極がほぼすべての高さを担う場合や、次数が無制限な場合は、この有限性だけでは解決できません。

### 出典と対応箇所

- [数体版 abc の公開命題](https://math.mit.edu/~drew/alpoge-anon-claude/projects/13-abc-number-fields/logs/AbcInequalityFields.lean) の `absoluteLogHeight`、`logarithmicRadical`、`SharpInequalityAt`、`SharpInequalityFixedDegree` を (4) に使いました。[Andrew Sutherland による検証報告](https://math.mit.edu/~drew/alpoge-anon-claude/projects/13-abc-number-fields/) が証明側 `AbcInequalityFieldsProved` の再検証結果を掲載しています。公開命題ファイル末尾の仮置きの宣言は証明側と区別しています。
- [Andrew Sutherland, 18.785, Lecture 12, Theorems 12.17, 12.26](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf) に判別式と different の関係、局所指数の上下限があります。
- [Martin Widmer, On certain infinite extensions of the rationals with Northcott property](https://www.math.tugraz.at/~widmer/Publications/Northprop.pdf) の冒頭に、高さと次数を有界にした有限性が記されています。
- [LANA の大域条件](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Cor312/ThetaData/GlobalField.lean)、[切断と極の重み](https://github.com/lana-agents/iut/blob/684d7466511692c69f7c5fe4e5a206d55c694320/Iut/Concrete/SectionAverage.lean) をもとにしています。局所補題は `PoleLedger.lean`、IV 版への換算とレベルの評価は `ThetaVolume.lean` を参照してください。
