/-
  1 マスから始めた「3 入力の規則」の行は、型の始まる段から先、ずっと同じ型で伸びる

  ■ 証明していること
  1. OEIS で「Empirical(経験則)」とだけ書かれ、証明が見当たらなかった 15 項目(8〜10 節)
       規則 145  A262859 A262860      規則  57  A266673 A266674
       規則  62  A266810              規則  99  A267127 A267128
       規則 109  A267206 A267207      規則 118  A267275 A267276
       規則 131  A267449 A267450      規則   3  A266074
       規則  22 とライフゲーム  A266382
  2. 256 規則のうち 219 規則で、型の始まる段から先、1 周期ごとの行がずっと型どおりになること(11 節)
       あいだの段も型で決まることは、11 節の catalogue_ok と 7 節の shapesOf_ok を合わせると言える

  ■ 確かめ方
       lean oeis_empirical_15.lean
     Lean 4.13.0。外部パッケージなし。2〜3 分。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1 節の定義と、8〜11 節の定理の文。途中の証明は Lean が確かめる。

  ■ 出典
     式は OEIS(https://oeis.org 、CC BY-SA 4.0)の各項目から。式を見つけて載せたのは Colin Barker さん、
     A266074 の母関数は Michael De Vlieger さん、A266382 の観察は Brook Estifanos さん。
-/

namespace Rows

/-! ## 1. 定義　ここだけは人が読んで、OEIS の言葉と合っているか確かめる -/

/-- Wolfram の番号付け。左・中・右の 3 マスを 2 進数と見て、規則番号のその桁を次の状態にする。 -/
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが ON。 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-- 時刻 t のマス x, x+1, …, x+n-1 を左から並べた列。 -/
def seg (R t : Nat) (x : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => cell R t x :: seg R t (x + 1) n

/-- 時刻 t の行。左端 -t から右端 t までの 2t+1 マス。 -/
def row (R t : Nat) : List Bool := seg R t (-(t : Int)) (2 * t + 1)

/-- 列を b 進数として読む。左が上の桁。 -/
def value (b : Nat) (w : List Bool) : Nat := w.foldl (fun a c => b * a + c.toNat) 0

/-- 列の中で c に等しいマスの数。 -/
def count (c : Bool) : List Bool → Nat
  | [] => 0
  | d :: w => (if d = c then 1 else 0) + count c w

/-- f 0 + f 1 + … + f n -/
def total (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => total f n + f (n + 1)

/-- Q(x)·A(x) の xⁿ の係数。A(x) = a 0 + a 1 x + a 2 x² + …、Q は係数の列(低い次数から)。 -/
def conv (a : Nat → Int) : List Int → Nat → Int
  | [], _ => 0
  | q :: _, 0 => q * a 0
  | q :: qs, n + 1 => q * a (n + 1) + conv a qs n

/-- 数列 a の母関数が P(x)/Q(x) であること。分母を払って Q(x)·A(x) = P(x) と書く。 -/
def GF (a : Nat → Int) (P Q : List Int) : Prop :=
  Q.getD 0 0 = 1 ∧ ∀ n, conv a Q n = P.getD n 0

/-- 多項式の和・定数倍・積(係数は低い次数から)。 -/
def padd : List Int → List Int → List Int
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: padd f g
def psmul (k : Int) (f : List Int) : List Int := f.map (k * ·)
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: f, g => padd (psmul a g) (0 :: pmul f g)
def prod : List (List Int) → List Int
  | [] => [1]
  | f :: fs => pmul f (prod fs)

/-! ## 2. 規則を 1 回かけることを、左から読む機械として書く -/

def out (R : Nat) : Bool × Bool → List Bool → List Bool
  | _, [] => []
  | q, c :: w => rule R q.1 q.2 c :: out R (q.2, c) w

def fin : Bool × Bool → List Bool → Bool × Bool
  | q, [] => q
  | q, c :: w => fin (q.2, c) w

/-- 光の届いていない外側のマスの状態。 -/
def bg (R : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => rule R (bg R t) (bg R t) (bg R t)

theorem out_seg (R t : Nat) (x : Int) (n : Nat) :
    out R (cell R t x, cell R t (x + 1)) (seg R t (x + 2) n) = seg R (t + 1) (x + 1) n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h := ih (x + 1)
    have e1 : x + 1 + 1 = x + 2 := by omega
    have e2 : x + 1 + 2 = x + 2 + 1 := by omega
    have e3 : x + 1 - 1 = x := by omega
    rw [e1, e2] at h
    simp only [seg, out, cell, h, e1, e3]

theorem cell_far (R t : Nat) (x : Int) (h : t < x.natAbs) : cell R t x = bg R t := by
  induction t generalizing x with
  | zero => simp only [cell, bg, decide_eq_false_iff_not]; omega
  | succ t ih => simp only [cell, bg, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

theorem seg_add (R t : Nat) (x : Int) (m n : Nat) :
    seg R t x (m + n) = seg R t x m ++ seg R t (x + m) n := by
  induction m generalizing x with
  | zero => simp [seg]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    have e2 : x + 1 + (m : Int) = x + ((m + 1 : Nat) : Int) := by omega
    rw [e, seg, seg, ih (x + 1), e2, List.cons_append]

theorem row_succ (R t : Nat) :
    row R (t + 1) = out R (bg R t, bg R t) (row R t ++ [bg R t, bg R t]) := by
  have h := out_seg R t (-(t : Int) - 2) (2 * t + 1 + 2)
  have e1 : -(t : Int) - 2 + 1 = -((t + 1 : Nat) : Int) := by omega
  have e2 : -(t : Int) - 2 + 2 = -(t : Int) := by omega
  have e3 : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by omega
  have c1 : cell R t (-(t : Int) - 2) = bg R t := cell_far R t _ (by omega)
  have c2 : cell R t (-((t + 1 : Nat) : Int)) = bg R t := cell_far R t _ (by omega)
  have c3 : cell R t (-(t : Int) + ((2 * t + 1 : Nat) : Int)) = bg R t := cell_far R t _ (by omega)
  have c4 : cell R t (-(t : Int) + ((2 * t + 1 : Nat) : Int) + 1) = bg R t := cell_far R t _ (by omega)
  rw [e1, e2, c1, c2, seg_add R t _ (2 * t + 1) 2] at h
  simp only [seg, c3, c4] at h
  simp only [row, e3]
  exact h.symm

theorem out_append (R : Nat) (q : Bool × Bool) (w₁ w₂ : List Bool) :
    out R q (w₁ ++ w₂) = out R q w₁ ++ out R (fin q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons c w ih =>
    show rule R q.1 q.2 c :: out R (q.2, c) (w ++ w₂) = rule R q.1 q.2 c :: (out R (q.2, c) w ++ out R (fin (q.2, c) w) w₂)
    rw [ih]

theorem fin_append (q : Bool × Bool) (w₁ w₂ : List Bool) :
    fin q (w₁ ++ w₂) = fin (fin q w₁) w₂ := by
  induction w₁ generalizing q with
  | nil => rfl
  | cons c w ih =>
    show fin (q.2, c) (w ++ w₂) = fin (fin (q.2, c) w) w₂
    rw [ih]

/-! ## 3. 型 u₀ v₁ˢ u₁ … vₖˢ uₖ -/

def rep (v : List Bool) : Nat → List Bool
  | 0 => []
  | s + 1 => v ++ rep v s

abbrev Blocks := List (List Bool × List Bool)
abbrev Shape := List Bool × Blocks

def tail (s : Nat) : Blocks → List Bool
  | [] => []
  | (v, u) :: bs => rep v s ++ (u ++ tail s bs)

/-- 型の s 番目の語。 -/
def ev (sh : Shape) (s : Nat) : List Bool := sh.1 ++ tail s sh.2

/-- 型の右端に語 w を付ける。 -/
def app : Blocks → List Bool → Blocks
  | [], w => [([], w)]
  | [(v, u)], w => [(v, u ++ w)]
  | x :: y :: bs, w => x :: app (y :: bs) w

theorem rep_nil (s : Nat) : rep [] s = [] := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [rep, ih, List.nil_append]

theorem app_ok (s : Nat) (w : List Bool) : ∀ bs : Blocks, tail s (app bs w) = tail s bs ++ w
  | [] => by simp [app, tail, rep_nil]
  | [(v, u)] => by simp [app, tail]
  | x :: y :: bs => by
    have h := app_ok s w (y :: bs)
    simp only [app, tail, h, List.append_assoc]

theorem rep_out (R : Nat) (q : Bool × Bool) (v : List Bool) (h : fin q v = q) (s : Nat) :
    out R q (rep v s) = rep (out R q v) s ∧ fin q (rep v s) = q := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih => simp only [rep, out_append, fin_append, h, ih.1, ih.2, and_self]

/-- 規則を 1 回かけた後の型。繰り返しの語を読んでも機械の状態が元に戻るときだけ答える。 -/
def imgT (R : Nat) : Bool × Bool → Blocks → Option Blocks
  | _, [] => some []
  | q, (v, u) :: bs =>
    if fin q v = q then
      match imgT R (fin q u) bs with
      | some bs' => some ((out R q v, out R q u) :: bs')
      | none => none
    else none

theorem imgT_ok (R s : Nat) : ∀ (bs bs' : Blocks) (q : Bool × Bool),
    imgT R q bs = some bs' → out R q (tail s bs) = tail s bs'
  | [], bs', q, h => by
    simp only [imgT, Option.some.injEq] at h; subst h; rfl
  | (v, u) :: bs, bs', q, h => by
    simp only [imgT] at h
    split at h
    · rename_i hq
      split at h
      · rename_i bs₂ h₂
        simp only [Option.some.injEq] at h; subst h
        have ih := imgT_ok R s bs bs₂ (fin q u) h₂
        have hr := rep_out R q v hq s
        simp only [tail, out_append, hr.1, hr.2, ih]
      · exact absurd h (by simp)
    · exact absurd h (by simp)

def img (R : Nat) (b : Bool) (sh : Shape) : Option Shape :=
  match imgT R (fin (b, b) sh.1) (app sh.2 [b, b]) with
  | some bs => some (out R (b, b) sh.1, bs)
  | none => none

theorem img_ok (R : Nat) (b : Bool) (sh sh' : Shape) (h : img R b sh = some sh') (s : Nat) :
    out R (b, b) (ev sh s ++ [b, b]) = ev sh' s := by
  simp only [img] at h
  split at h
  · rename_i bs hb
    simp only [Option.some.injEq] at h; subst h
    simp only [ev, List.append_assoc, ← app_ok, out_append, imgT_ok R s _ _ _ hb]
  · exact absurd h (by simp)

/-! ## 4. 1 周期後の型が「s を 1 増やした型」と同じ語かを調べる -/

/-- 繰り返しを右へ n 文字ずらす。 (cV)ˢ c U = c (Vc)ˢ U -/
def slide : Nat → List Bool → List Bool → Option (List Bool × List Bool × List Bool)
  | 0, v, u => some ([], v, u)
  | n + 1, c :: v, d :: u =>
    if c = d then
      match slide n (v ++ [c]) u with
      | some (m, v', u') => some (c :: m, v', u')
      | none => none
    else none
  | _ + 1, _, _ => none

theorem rep_rot (c : Bool) (v u : List Bool) (s : Nat) :
    rep (c :: v) s ++ (c :: u) = c :: (rep (v ++ [c]) s ++ u) := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [rep, List.append_assoc, ih, List.cons_append, List.nil_append]

theorem slide_ok (s : Nat) : ∀ (n : Nat) (v u m v' u' : List Bool),
    slide n v u = some (m, v', u') → rep v s ++ u = m ++ (rep v' s ++ u')
  | 0, v, u, m, v', u', h => by
    simp only [slide, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | n + 1, c :: v, d :: u, m, v', u', h => by
    simp only [slide] at h
    split at h
    · rename_i hc; subst hc
      split at h
      · rename_i m₂ v₂ u₂ h₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [rep_rot, slide_ok s n _ _ _ _ _ h₂, List.cons_append]
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | _ + 1, [], u, m, v', u', h => by simp [slide] at h
  | _ + 1, c :: v, [], m, v', u', h => by simp [slide] at h

def alignT : List Bool → List Bool → Blocks → Blocks → Bool
  | x, y, [], [] => decide (x = y)
  | x, y, (v, u) :: bs, (w, z) :: bs' =>
    match slide (y.length - x.length) v u with
    | some (m, v', u') => decide (x ++ m = y) && (decide (v' = w) && alignT u' z bs bs')
    | none => false
  | _, _, _, _ => false

theorem alignT_ok (s : Nat) : ∀ (bs bs' : Blocks) (x y : List Bool),
    alignT x y bs bs' = true → x ++ tail s bs = y ++ tail s bs'
  | [], [], x, y, h => by simp only [alignT, decide_eq_true_eq] at h; rw [h]
  | (v, u) :: bs, (w, z) :: bs', x, y, h => by
    simp only [alignT] at h
    split at h
    · rename_i m v' u' hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have ih := alignT_ok s bs bs' u' z h3
      have hl := slide_ok s _ _ _ _ _ _ hs
      simp only [tail]
      rw [← List.append_assoc (rep v s), hl, ← ih, ← h1, h2]
      simp only [List.append_assoc]
    · exact absurd h (by simp)
  | [], (_, _) :: _, x, y, h => by simp [alignT] at h
  | (_, _) :: _, [], x, y, h => by simp [alignT] at h

def growT : Blocks → List Bool × Blocks
  | [] => ([], [])
  | (v, u) :: bs => (v, (v, u ++ (growT bs).1) :: (growT bs).2)

/-- s を 1 増やした型。 -/
def grow (sh : Shape) : Shape := (sh.1 ++ (growT sh.2).1, (growT sh.2).2)

theorem growT_ok (s : Nat) : ∀ bs : Blocks, tail (s + 1) bs = (growT bs).1 ++ tail s (growT bs).2
  | [] => rfl
  | (v, u) :: bs => by simp only [tail, growT, rep, growT_ok s bs, List.append_assoc]

theorem ev_grow (sh : Shape) (s : Nat) : ev (grow sh) s = ev sh (s + 1) := by
  simp only [ev, grow, growT_ok, List.append_assoc]

/-- p 回かける。途中の型を全部残す。 -/
def imgs (R : Nat) : Nat → Bool → Shape → Option (List Shape × Bool × Shape)
  | 0, b, sh => some ([], b, sh)
  | p + 1, b, sh =>
    match img R b sh with
    | some sh' =>
      match imgs R p (rule R b b b) sh' with
      | some (l, b', e) => some (sh :: l, b', e)
      | none => none
    | none => none

theorem imgs_ok (R : Nat) : ∀ (p : Nat) (b b' : Bool) (sh e : Shape) (l : List Shape),
    imgs R p b sh = some (l, b', e) → ∀ t s, row R t = ev sh s → bg R t = b →
      (∀ r, r < p → row R (t + r) = ev (l.getD r ([], [])) s) ∧
      row R (t + p) = ev e s ∧ bg R (t + p) = b'
  | 0, b, b', sh, e, l, h, t, s, hr, hb => by
    simp only [imgs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun r h => absurd h (by omega), hr, hb⟩
  | p + 1, b, b', sh, e, l, h, t, s, hr, hb => by
    simp only [imgs] at h
    split at h
    · rename_i sh' h1
      split at h
      · rename_i l₂ b₂ e₂ h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have r1 : row R (t + 1) = ev sh' s := by
          rw [row_succ, hr, hb]; exact img_ok R b sh sh' h1 s
        have b1 : bg R (t + 1) = rule R b b b := by simp only [bg, hb]
        have ih := imgs_ok R p _ _ _ _ _ h2 (t + 1) s r1 b1
        have e1 : t + 1 + p = t + (p + 1) := by omega
        rw [e1] at ih
        refine ⟨fun r hlt => ?_, ih.2⟩
        cases r with
        | zero => simpa using hr
        | succ r =>
          have := ih.1 r (by omega)
          rw [show t + (r + 1) = t + 1 + r by omega, this]
          simp
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- 行を上から順に計算する(定義どおりに計算すると 3ᵗ 回かかるので、こちらを使う)。 -/
def rows (R : Nat) : Nat → List Bool × Bool
  | 0 => ([true], false)
  | t + 1 =>
    match rows R t with
    | (w, b) => (out R (b, b) (w ++ [b, b]), rule R b b b)

theorem rows_ok (R t : Nat) : rows R t = (row R t, bg R t) := by
  induction t with
  | zero => simp [rows, row, seg, cell, bg]
  | succ t ih => simp only [rows, ih, row_succ, bg]

/-- 帰納法の本体。始めの行と「1 周期後 = s を 1 増やした型」だけから、全部の s で型が決まる。 -/
theorem period (R p T : Nat) (b : Bool) (sh e : Shape) (l : List Shape)
    (h0 : rows R T = (ev sh 0, b)) (hi : imgs R p b sh = some (l, b, e))
    (ha : alignT e.1 (grow sh).1 e.2 (grow sh).2 = true) (s : Nat) :
    row R (T + p * s) = ev sh s ∧ bg R (T + p * s) = b := by
  rw [rows_ok] at h0
  injection h0 with h1 h2
  induction s with
  | zero => exact ⟨h1, h2⟩
  | succ s ih =>
    have h := imgs_ok R p b b sh e l hi (T + p * s) s ih.1 ih.2
    have e1 : T + p * (s + 1) = T + p * s + p := by rw [Nat.mul_succ]; omega
    rw [e1]
    refine ⟨?_, h.2.2⟩
    rw [h.2.1, ← ev_grow]
    exact alignT_ok s _ _ _ _ ha

theorem shapes_ok (R p T : Nat) (b : Bool) (sh e : Shape) (l : List Shape)
    (h0 : rows R T = (ev sh 0, b)) (hi : imgs R p b sh = some (l, b, e))
    (ha : alignT e.1 (grow sh).1 e.2 (grow sh).2 = true) (s r : Nat) (hr : r < p) :
    row R (T + p * s + r) = ev (l.getD r ([], [])) s := by
  have h := period R p T b sh e l h0 hi ha s
  exact (imgs_ok R p b b sh e l hi (T + p * s) s h.1 h.2).1 r hr

/-! ## 5. 型の値は bˢ の多項式、マスの数は s の 1 次式になる -/

theorem ipow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

theorem ipow_mul (a : Int) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, Int.pow_zero, Int.pow_zero]
  | succ n ih => rw [Nat.mul_succ, ipow_add, Int.pow_succ, ih]

theorem one_ipow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih, Int.one_mul]

/-- 多項式 c₀ + c₁ y + c₂ y² + … の値。 -/
def peval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * peval cs y

theorem peval_padd : ∀ (f g : List Int) (y : Int), peval (padd f g) y = peval f y + peval g y
  | [], g, y => by simp [padd, peval]
  | a :: f, [], y => by simp [padd, peval]
  | a :: f, b :: g, y => by
    simp only [padd, peval, peval_padd f g y, Int.mul_add]; omega

theorem peval_psmul (k : Int) : ∀ (f : List Int) (y : Int), peval (psmul k f) y = k * peval f y
  | [], y => by simp [psmul, peval]
  | a :: f, y => by
    have h := peval_psmul k f y
    simp only [psmul] at h
    simp only [psmul, List.map_cons, peval, h, Int.mul_add]
    rw [Int.mul_left_comm]

/-- f(y) から k·f(m·y) を作る。 -/
def pscale (m : Int) : Int → List Int → List Int
  | _, [] => []
  | k, c :: cs => (k * c) :: pscale m (k * m) cs

theorem peval_pscale (m : Int) : ∀ (f : List Int) (k y : Int),
    peval (pscale m k f) y = k * peval f (m * y)
  | [], k, y => by simp [pscale, peval]
  | c :: cs, k, y => by
    simp only [pscale, peval, peval_pscale m cs, Int.mul_add]
    congr 1
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/-- yᵏ·f(y) -/
def pshift : Nat → List Int → List Int
  | 0, f => f
  | k + 1, f => 0 :: pshift k f

theorem peval_pshift : ∀ (k : Nat) (f : List Int) (y : Int), peval (pshift k f) y = y ^ k * peval f y
  | 0, f, y => by rw [pshift, Int.pow_zero, Int.one_mul]
  | k + 1, f, y => by
    simp only [pshift, peval, peval_pshift k f y, Int.pow_succ, Int.zero_add]
    rw [← Int.mul_assoc, Int.mul_comm y]

theorem peval_zero : ∀ (f : List Int) (y : Int), (f.all fun x => decide (x = 0)) = true → peval f y = 0
  | [], _, _ => rfl
  | c :: cs, y, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [peval, h.1, peval_zero cs y h.2, Int.mul_zero, Int.add_zero]

theorem value_acc (b : Nat) : ∀ (w : List Bool) (a : Nat),
    w.foldl (fun a c => b * a + c.toNat) a = a * b ^ w.length + value b w
  | [], a => by simp [value]
  | c :: w, a => by
    have h1 := value_acc b w (b * a + c.toNat)
    have h2 := value_acc b w (b * 0 + c.toNat)
    simp only [value, List.foldl_cons, List.length_cons] at h1 h2 ⊢
    rw [h1, h2, Nat.pow_succ, Nat.add_mul, Nat.add_mul, Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
    have : b * a * b ^ w.length = a * (b ^ w.length * b) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega

theorem value_append (b : Nat) (w₁ w₂ : List Bool) :
    value b (w₁ ++ w₂) = value b w₁ * b ^ w₂.length + value b w₂ := by
  simp only [value, List.foldl_append]
  exact value_acc b w₂ _

theorem rep_len (v : List Bool) (s : Nat) : (rep v s).length = v.length * s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [rep, List.length_append, ih, Nat.mul_succ]; omega

/-- 繰り返し以外の長さの合計と、s が 1 増えるごとに伸びる長さ。 -/
def lens : Blocks → Nat × Nat
  | [] => (0, 0)
  | (v, u) :: bs => (u.length + (lens bs).1, v.length + (lens bs).2)

theorem tail_len (s : Nat) : ∀ bs : Blocks, (tail s bs).length = (lens bs).1 + (lens bs).2 * s
  | [] => by simp [tail, lens]
  | (v, u) :: bs => by
    simp only [tail, lens, List.length_append, rep_len, tail_len s bs, Nat.add_mul]; omega

theorem value_rep (b : Nat) (v : List Bool) (s : Nat) :
    ((b : Int) ^ v.length - 1) * (value b (rep v s) : Int) =
      (value b v : Int) * (((b : Int) ^ s) ^ v.length - 1) := by
  induction s with
  | zero => simp only [rep, value, List.foldl_nil, Int.pow_zero, one_ipow, Int.sub_self, Int.mul_zero, Int.natCast_zero]
  | succ s ih =>
    have e : ((b : Int) ^ (s + 1)) ^ v.length = (b : Int) ^ v.length * ((b : Int) ^ s) ^ v.length := by
      rw [← ipow_mul, ← ipow_mul, ← ipow_add]; congr 1; rw [Nat.succ_mul]; omega
    have e2 : ((b ^ (rep v s).length : Nat) : Int) = ((b : Int) ^ s) ^ v.length := by
      rw [rep_len, Int.natCast_pow, ← ipow_mul, Nat.mul_comm]
    rw [rep, value_append, Int.natCast_add, Int.natCast_mul, e2, e]
    generalize ((b : Int) ^ s) ^ v.length = Y at *
    generalize (b : Int) ^ v.length = B at *
    generalize (value b v : Int) = V at *
    generalize (value b (rep v s) : Int) = X at *
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.mul_one] at ih ⊢
    have : B * (V * Y) = V * (B * Y) := Int.mul_left_comm _ _ _
    omega

/-- (M, F):　M × (型の値) = F(bˢ) となる整数 M と多項式 F。 -/
def cf (b : Nat) : Blocks → Int × List Int
  | [] => (1, [])
  | (v, u) :: bs =>
    let D : Int := (b : Int) ^ v.length - 1
    let A : Int := (cf b bs).1 * (value b v : Int) * (b : Int) ^ (u.length + (lens bs).1)
    let B : Int := D * (cf b bs).1 * (value b u : Int) * (b : Int) ^ (lens bs).1 - A
    (D * (cf b bs).1, padd (pshift (lens bs).2 (padd (pshift v.length [A]) [B])) (psmul D (cf b bs).2))

theorem cf_ok (b s : Nat) : ∀ bs : Blocks,
    (cf b bs).1 * (value b (tail s bs) : Int) = peval (cf b bs).2 ((b : Int) ^ s)
  | [] => by simp [cf, tail, value, peval]
  | (v, u) :: bs => by
    have ih := cf_ok b s bs
    have hr := value_rep b v s
    have e1 : ((b ^ (tail s bs).length : Nat) : Int) = (b : Int) ^ (lens bs).1 * ((b : Int) ^ s) ^ (lens bs).2 := by
      rw [tail_len, Int.natCast_pow, ipow_add, ← ipow_mul, Nat.mul_comm s]
    simp only [cf, tail, value_append, List.length_append, peval_padd, peval_pshift, peval_psmul, peval,
      Int.natCast_add, Int.natCast_mul, Nat.pow_add, e1, ← ih, ipow_add, Int.mul_zero, Int.add_zero]
    rw [Int.natCast_pow]
    generalize ((b : Int) ^ s) ^ (lens bs).2 = G at *
    generalize ((b : Int) ^ s) ^ v.length = Y at *
    generalize (b : Int) ^ v.length - 1 = D at *
    generalize (b : Int) ^ u.length = Bu at *
    generalize (b : Int) ^ (lens bs).1 = C at *
    generalize (value b v : Int) = V at *
    generalize (value b u : Int) = U at *
    generalize (value b (rep v s) : Int) = X at *
    generalize (value b (tail s bs) : Int) = Z at *
    generalize (cf b bs).1 = M at *
    -- D * M * (X * (Bu * (C * G)) + (U * (C * G) + Z)) と、展開した多項式の比較
    have h1 : D * M * (X * (Bu * (C * G))) = (D * X) * (M * (Bu * (C * G))) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [Int.mul_add, h1, hr]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega

/-- 行全体の型について、M × (値) = F(bˢ)。 -/
def shapeF (b : Nat) (sh : Shape) : List Int :=
  padd (pshift (lens sh.2).2 [(cf b sh.2).1 * (value b sh.1 : Int) * (b : Int) ^ (lens sh.2).1]) (cf b sh.2).2

theorem shapeF_ok (b s : Nat) (sh : Shape) :
    (cf b sh.2).1 * (value b (ev sh s) : Int) = peval (shapeF b sh) ((b : Int) ^ s) := by
  have ih := cf_ok b s sh.2
  have e1 : ((b ^ (tail s sh.2).length : Nat) : Int)
      = (b : Int) ^ (lens sh.2).1 * ((b : Int) ^ s) ^ (lens sh.2).2 := by
    rw [tail_len, Int.natCast_pow, ipow_add, ← ipow_mul, Nat.mul_comm s]
  simp only [ev, shapeF, value_append, peval_padd, peval_pshift, peval, Int.natCast_add, Int.natCast_mul, e1, ← ih,
    Int.mul_add, Int.mul_zero, Int.add_zero]
  congr 1
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem count_append (c : Bool) : ∀ w₁ w₂ : List Bool, count c (w₁ ++ w₂) = count c w₁ + count c w₂
  | [], w₂ => by simp [count]
  | d :: w, w₂ => by
    show (if d = c then 1 else 0) + count c (w ++ w₂) = (if d = c then 1 else 0) + count c w + count c w₂
    rw [count_append c w w₂]; omega

theorem count_rep (c : Bool) (v : List Bool) (s : Nat) : count c (rep v s) = count c v * s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [rep, count_append, ih, Nat.mul_succ]; omega

/-- 数えるときの (定数, s の係数)。 -/
def cnt (c : Bool) : Blocks → Nat × Nat
  | [] => (0, 0)
  | (v, u) :: bs => (count c u + (cnt c bs).1, count c v + (cnt c bs).2)

theorem cnt_ok (c : Bool) (s : Nat) : ∀ bs : Blocks, count c (tail s bs) = (cnt c bs).1 + (cnt c bs).2 * s
  | [] => by simp [tail, cnt, count]
  | (v, u) :: bs => by
    simp only [tail, cnt, count_append, count_rep, cnt_ok c s bs, Nat.add_mul]; omega

def countF (c : Bool) (sh : Shape) : List Int :=
  [((count c sh.1 + (cnt c sh.2).1 : Nat) : Int), ((cnt c sh.2).2 : Int)]

theorem countF_ok (c : Bool) (s : Nat) (sh : Shape) :
    (1 : Int) * (count c (ev sh s) : Int) = peval (countF c sh) (s : Int) := by
  simp only [ev, countF, count_append, cnt_ok, peval, Int.mul_zero, Int.add_zero, Int.one_mul, Int.natCast_add,
    Int.natCast_mul]
  rw [Int.mul_comm (s : Int)]
  omega

/-! ## 6. 母関数の式を、有限個の計算で全部の n について確かめる -/

/-- s をずらす操作を、多項式の係数の計算に直したもの。 -/
structure Kind where
  y : Nat → Int
  shift : Nat → List Int → List Int
  ok : ∀ (e : Nat) (f : List Int) (s : Nat), peval (shift e f) (y s) = peval f (y (e + s))

/-- b 進数の値のとき(y = bˢ)。 -/
def powK (b : Nat) : Kind where
  y := fun s => (b : Int) ^ s
  shift := fun e f => pscale ((b : Int) ^ e) 1 f
  ok := by intro e f s; simp only [peval_pscale, Int.one_mul, ← ipow_add]

/-- f(e + s) の係数。 -/
def tshift (e : Int) : List Int → List Int
  | [] => []
  | c :: cs => padd [c] (padd (psmul e (tshift e cs)) (0 :: tshift e cs))

theorem peval_tshift (e y : Int) : ∀ f : List Int, peval (tshift e f) y = peval f (e + y)
  | [] => rfl
  | c :: cs => by
    simp only [tshift, peval_padd, peval_psmul, peval, peval_tshift e y cs, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.add_mul]

/-- マスの数のとき(y = s)。 -/
def linK : Kind where
  y := fun s => (s : Int)
  shift := fun e f => tshift (e : Int) f
  ok := by intro e f s; simp only [peval_tshift, Int.natCast_add]

/-- n = T + p(e+s) + r での conv を、s によらない係数の多項式として書く。 -/
def resid (K : Kind) (p : Nat) (fs : List (List Int)) : List Int → Nat → Nat → Option (List Int)
  | [], _, _ => some []
  | [q], e, r => some (psmul q (K.shift e (fs.getD r [])))
  | q :: q' :: qs, e, r + 1 =>
    match resid K p fs (q' :: qs) e r with
    | some g => some (padd (psmul q (K.shift e (fs.getD (r + 1) []))) g)
    | none => none
  | q :: q' :: qs, e + 1, 0 =>
    match resid K p fs (q' :: qs) e (p - 1) with
    | some g => some (padd (psmul q (K.shift (e + 1) (fs.getD 0 []))) g)
    | none => none
  | _ :: _ :: _, 0, 0 => none

theorem conv_single (a : Nat → Int) (q : Int) (n : Nat) : conv a [q] n = q * a n := by
  cases n <;> simp [conv]

theorem resid_ok (K : Kind) (a : Nat → Int) (M : Int) (p T : Nat) (hp : 0 < p) (fs : List (List Int))
    (hrep : ∀ s r, r < p → M * a (T + p * s + r) = peval (fs.getD r []) (K.y s)) (s : Nat) :
    ∀ (Q : List Int) (e r : Nat) (g : List Int), r < p → resid K p fs Q e r = some g →
      M * conv a Q (T + p * (e + s) + r) = peval g (K.y s)
  | [], e, r, g, _, h => by
    simp only [resid, Option.some.injEq] at h; subst h; simp [conv, peval]
  | [q], e, r, g, hr, h => by
    simp only [resid, Option.some.injEq] at h; subst h
    rw [conv_single, Int.mul_left_comm, hrep _ _ hr, peval_psmul, K.ok]
  | q :: q' :: qs, e, r + 1, g, hr, h => by
    simp only [resid] at h
    split at h
    · rename_i g₂ h₂
      simp only [Option.some.injEq] at h; subst h
      have ih := resid_ok K a M p T hp fs hrep s (q' :: qs) e r g₂ (by omega) h₂
      have e1 : T + p * (e + s) + (r + 1) = T + p * (e + s) + r + 1 := by omega
      have h0 := hrep (e + s) (r + 1) hr
      rw [e1] at h0
      rw [e1, conv, Int.mul_add, ih, Int.mul_left_comm, h0, peval_padd, peval_psmul, K.ok]
    · exact absurd h (by simp)
  | q :: q' :: qs, e + 1, 0, g, hr, h => by
    simp only [resid] at h
    split at h
    · rename_i g₂ h₂
      simp only [Option.some.injEq] at h; subst h
      have ih := resid_ok K a M p T hp fs hrep s (q' :: qs) e (p - 1) g₂ (by omega) h₂
      have e1 : T + p * (e + 1 + s) + 0 = T + p * (e + s) + (p - 1) + 1 := by
        rw [show e + 1 + s = e + s + 1 by omega, Nat.mul_succ]; omega
      have h0 := hrep (e + 1 + s) 0 hr
      rw [e1] at h0
      rw [e1, conv, Int.mul_add, ih, Int.mul_left_comm, h0, peval_padd, peval_psmul, K.ok]
    · exact absurd h (by simp)
  | _ :: _ :: _, 0, 0, _, _, h => by simp [resid] at h

theorem conv_congr (a a' : Nat → Int) : ∀ (Q : List Int) (n : Nat), (∀ i, i ≤ n → a i = a' i) → conv a Q n = conv a' Q n
  | [], _, _ => by simp [conv]
  | q :: _, 0, h => by simp only [conv, h 0 (Nat.le_refl 0)]
  | q :: qs, n + 1, h => by
    simp only [conv, h (n + 1) (Nat.le_refl _), conv_congr a a' qs n (fun i hi => h i (by omega))]

/-- 上から N 行ぶんの f(行) を順に計算する。 -/
def scan (R : Nat) (f : List Bool → Int) : Nat → List Bool → Bool → List Int
  | 0, _, _ => []
  | n + 1, w, b => f w :: scan R f n (out R (b, b) (w ++ [b, b])) (rule R b b b)

theorem scan_ok (R : Nat) (f : List Bool → Int) : ∀ (N t i : Nat), i < N →
    (scan R f N (row R t) (bg R t)).getD i 0 = f (row R (t + i))
  | 0, _, _, h => absurd h (by omega)
  | N + 1, t, 0, _ => by simp [scan]
  | N + 1, t, i + 1, h => by
    have ih := scan_ok R f N (t + 1) i (by omega)
    rw [row_succ, bg] at ih
    rw [show t + (i + 1) = t + 1 + i by omega]
    simpa [scan] using ih

def checkHead (L P Q : List Int) (N : Nat) : Bool :=
  (List.range N).all fun n => decide (conv (fun i => L.getD i 0) Q n = P.getD n 0)

def checkRes (K : Kind) (p : Nat) (fs : List (List Int)) (Q : List Int) (S : Nat) : Bool :=
  (List.range p).all fun r =>
    match resid K p fs Q S r with
    | some g => g.all fun x => decide (x = 0)
    | none => false

theorem gf_core (K : Kind) (a : Nat → Int) (M : Int) (hM : M ≠ 0) (p T S : Nat) (hp : 0 < p) (fs : List (List Int))
    (hrep : ∀ s r, r < p → M * a (T + p * s + r) = peval (fs.getD r []) (K.y s))
    (P Q L : List Int) (hL : ∀ i, i < T + p * S → L.getD i 0 = a i) (hQ : Q.getD 0 0 = 1)
    (hP : P.length ≤ T + p * S) (hhead : checkHead L P Q (T + p * S) = true)
    (hres : checkRes K p fs Q S = true) : GF a P Q := by
  refine ⟨hQ, fun n => ?_⟩
  by_cases hn : n < T + p * S
  · simp only [checkHead, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hhead
    rw [← hhead n hn]
    exact conv_congr _ _ Q n (fun i hi => (hL i (by omega)).symm)
  · have hlt : (n - (T + p * S)) % p < p := Nat.mod_lt _ hp
    have hdm := Nat.div_add_mod (n - (T + p * S)) p
    have hrw : n = T + p * (S + (n - (T + p * S)) / p) + (n - (T + p * S)) % p := by
      rw [Nat.mul_add]; omega
    simp only [checkRes, List.all_eq_true, List.mem_range] at hres
    have hr := hres _ hlt
    split at hr
    · rename_i g hg
      have h := resid_ok K a M p T hp fs hrep ((n - (T + p * S)) / p) Q S _ g hlt hg
      rw [← hrw, peval_zero g _ hr] at h
      have h0 : conv a Q n = 0 := by
        rcases Int.mul_eq_zero.mp h with h | h
        · exact absurd h hM
        · exact h
      have hp0 : P.getD n 0 = 0 := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by omega)]; rfl
      rw [h0, hp0]
    · exact absurd hr (by simp)

/-! ## 7. 証明書の検査　(周期 p、始まりの段 T、型 sh、確かめる周期の数 S) -/

/-- 型の部分の検査。通れば、T 段目から先のすべての行が型で決まる。 -/
def shapesOf (R p T : Nat) (sh : Shape) : Option (List Shape) :=
  match rows R T with
  | (w, b) =>
    match imgs R p b sh with
    | some (l, b', e) =>
      if w = ev sh 0 ∧ b' = b ∧ l.length = p ∧ alignT e.1 (grow sh).1 e.2 (grow sh).2 = true then some l else none
    | none => none

theorem shapesOf_ok (R p T : Nat) (sh : Shape) (l : List Shape) (h : shapesOf R p T sh = some l) :
    l.length = p ∧ ∀ s r, r < p → row R (T + p * s + r) = ev (l.getD r ([], [])) s := by
  simp only [shapesOf] at h
  split at h
  · rename_i l₂ b' e hi
    split at h
    · rename_i hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      simp only [Option.some.injEq] at h; subst h; subst h2
      refine ⟨h3, fun s r hr => ?_⟩
      exact shapes_ok R p T _ sh e l₂ (by rw [← h1]) hi h4 s r hr
    · exact absurd h (by simp)
  · exact absurd h (by simp)

def checkValue (R b p T S : Nat) (sh : Shape) (P Q : List Int) : Bool :=
  match shapesOf R p T sh with
  | some l =>
    decide (0 < p) && (decide ((cf b sh.2).1 ≠ 0) && ((l.all fun x => decide ((cf b x.2).1 = (cf b sh.2).1)) &&
      (decide (Q.getD 0 0 = 1) && (decide (P.length ≤ T + p * S) &&
        (checkHead (scan R (fun w => (value b w : Int)) (T + p * S) [true] false) P Q (T + p * S) &&
          checkRes (powK b) p (l.map (shapeF b)) Q S)))))
  | none => false

theorem getD_map {α β : Type} (f : α → β) (d : α) (d' : β) : ∀ (l : List α) (r : Nat), r < l.length →
    (l.map f).getD r d' = f (l.getD r d)
  | [], r, h => absurd h (by simp)
  | x :: l, 0, _ => rfl
  | x :: l, r + 1, h => by
    have := getD_map f d d' l r (by simpa using h)
    simpa using this

theorem getD_mem {α : Type} (d : α) : ∀ (l : List α) (r : Nat), r < l.length → l.getD r d ∈ l
  | [], r, h => absurd h (by simp)
  | x :: l, 0, _ => by simp
  | x :: l, r + 1, h => by
    have := getD_mem d l r (by simpa using h)
    simp only [List.getD_cons_succ]
    exact List.mem_cons_of_mem _ this

theorem row_zero (R : Nat) : row R 0 = [true] := by simp [row, seg, cell]

/-- 【主定理 1】検査が通れば、行を b 進数として読んだ数列の母関数は P/Q である。 -/
theorem gf_value (R b p T S : Nat) (sh : Shape) (P Q : List Int) (h : checkValue R b p T S sh P Q = true) :
    GF (fun n => (value b (row R n) : Int)) P Q := by
  simp only [checkValue] at h
  split at h
  · rename_i l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hM, hall, hQ, hP, hhead, hres⟩ := h
    obtain ⟨hlen, hrow⟩ := shapesOf_ok R p T sh l hl
    refine gf_core (powK b) _ (cf b sh.2).1 hM p T S hp _ ?_ P Q _ ?_ hQ hP hhead hres
    · intro s r hr
      rw [getD_map (shapeF b) ([], []) [] l r (by omega)]
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      have hm := hall _ (getD_mem ([], []) l r (by omega))
      simp only [hrow s r hr, ← hm]
      exact shapeF_ok b s _
    · intro i hi
      have := scan_ok R (fun w => (value b w : Int)) (T + p * S) 0 i hi
      rw [row_zero, Nat.zero_add] at this
      exact this
  · exact absurd h (by simp)

def checkCount (R : Nat) (c : Bool) (p T S : Nat) (sh : Shape) (P Q : List Int) : Bool :=
  match shapesOf R p T sh with
  | some l =>
    decide (0 < p) && (decide (Q.getD 0 0 = 1) && (decide (P.length ≤ T + p * S) &&
      (checkHead (scan R (fun w => (count c w : Int)) (T + p * S) [true] false) P Q (T + p * S) &&
        checkRes linK p (l.map (countF c)) Q S)))
  | none => false

/-- 【主定理 2】検査が通れば、行の中の c のマスの数の母関数は P/Q である。 -/
theorem gf_count (R : Nat) (c : Bool) (p T S : Nat) (sh : Shape) (P Q : List Int)
    (h : checkCount R c p T S sh P Q = true) : GF (fun n => (count c (row R n) : Int)) P Q := by
  simp only [checkCount] at h
  split at h
  · rename_i l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hQ, hP, hhead, hres⟩ := h
    obtain ⟨hlen, hrow⟩ := shapesOf_ok R p T sh l hl
    refine gf_core linK _ 1 (by decide) p T S hp _ ?_ P Q _ ?_ hQ hP hhead hres
    · intro s r hr
      rw [getD_map (countF c) ([], []) [] l r (by omega)]
      simp only [hrow s r hr]
      exact countF_ok c s _
    · intro i hi
      have := scan_ok R (fun w => (count c w : Int)) (T + p * S) 0 i hi
      rw [row_zero, Nat.zero_add] at this
      exact this
  · exact absurd h (by simp)

theorem conv_padd (a : Nat → Int) : ∀ (f g : List Int) (n : Nat), conv a (padd f g) n = conv a f n + conv a g n
  | [], g, n => by simp [padd, conv]
  | x :: f, [], n => by simp [padd, conv]
  | x :: f, y :: g, 0 => by simp only [padd, conv, Int.add_mul]
  | x :: f, y :: g, n + 1 => by simp only [padd, conv, Int.add_mul, conv_padd a f g n]; omega

theorem conv_psmul (a : Nat → Int) (k : Int) : ∀ (f : List Int) (n : Nat), conv a (psmul k f) n = k * conv a f n
  | [], n => by simp [psmul, conv]
  | x :: f, 0 => by simp only [psmul, List.map_cons, conv, Int.mul_assoc]
  | x :: f, n + 1 => by
    have h := conv_psmul a k f n
    simp only [psmul] at h
    simp only [psmul, List.map_cons, conv, Int.mul_assoc, h, Int.mul_add]

theorem conv_total (f : Nat → Int) : ∀ (Q : List Int) (n : Nat),
    conv (total f) Q (n + 1) = conv (total f) Q n + conv f Q (n + 1)
  | [], n => by simp [conv]
  | q :: qs, 0 => by
    have : conv (total f) qs 0 = conv f qs 0 := by cases qs <;> simp [conv, total]
    simp only [conv, total, Int.mul_add, this]; omega
  | q :: qs, n + 1 => by
    have ih := conv_total f qs n
    simp only [conv, total, Int.mul_add] at ih ⊢; omega

/-- 1 段目からの合計にすると、母関数の分母に (1 - x) が掛かる。 -/
theorem gf_total (f : Nat → Int) (P : List Int) (Qs : List (List Int)) (h : GF f P (prod Qs)) :
    GF (total f) P (prod ([1, -1] :: Qs)) := by
  obtain ⟨h1, h2⟩ := h
  have e : prod ([1, -1] :: Qs) = padd (psmul 1 (prod Qs)) (0 :: padd (psmul (-1) (prod Qs)) [0]) := rfl
  have key : ∀ n, conv (total f) (prod ([1, -1] :: Qs)) n = conv f (prod Qs) n := by
    intro n
    rw [e, conv_padd, conv_psmul]
    cases n with
    | zero =>
      have : conv (total f) (prod Qs) 0 = conv f (prod Qs) 0 := by
        cases prod Qs <;> simp [conv, total]
      simp [conv, this]
    | succ n =>
      have h0 : conv (total f) [0] n = 0 := by rw [conv_single]; simp
      simp only [conv, conv_padd, conv_psmul, h0, conv_total]; omega
  refine ⟨?_, fun n => by rw [key, h2]⟩
  rw [e]
  cases hq : prod Qs with
  | nil => rw [hq] at h1; simp at h1
  | cons q qs => rw [hq] at h1; simp only [psmul, List.map_cons, padd, List.getD_cons_zero] at h1 ⊢; omega

/-- 型の意味。T + p·s 段目の行は、型の s 番目の語そのもの。s は 0, 1, 2, … のどれでもよい。 -/
theorem row_shape (R p T : Nat) (sh : Shape) (h : (shapesOf R p T sh).isSome = true) (s : Nat) :
    row R (T + p * s) = ev sh s := by
  cases hl : shapesOf R p T sh with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some l =>
    simp only [shapesOf] at hl
    split at hl
    · rename_i l₂ b' e hi
      split at hl
      · rename_i hc
        obtain ⟨h1, h2, _, h4⟩ := hc
        subst h2
        exact (period R p T _ sh e l₂ (by rw [← h1]) hi h4 s).1
      · exact absurd hl (by simp)
    · exact absurd hl (by simp)

/-! ## 8. 証明書と、OEIS の式

型は ("u₀", [("v₁", "u₁"), …])。1 が ON、0 が OFF。
たとえば規則 62 は、15+12s 段目の行が
  11011011011011011 (011011011011)ˢ 11010110001111 (010110001111)ˢ
だと言っている。ここまでの定理が、これを全部の s について確かめる。 -/

def bits (s : String) : List Bool := s.toList.map (· == '1')
def shape (u : String) (bs : List (String × String)) : Shape := (bits u, bs.map fun x => (bits x.1, bits x.2))

/-- 上から N 行ぶんの値。定義どおりの行の値と一致する(terms_ok)。 -/
def terms (R : Nat) (f : List Bool → Int) (N : Nat) : List Int := scan R f N [true] false
theorem terms_ok (R : Nat) (f : List Bool → Int) (N i : Nat) (h : i < N) : (terms R f N).getD i 0 = f (row R i) := by
  have := scan_ok R f N 0 i h
  rw [row_zero, Nat.zero_add] at this; exact this

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def shape62 : Shape := shape "11011011011011011" [("011011011011", "11010110001111"), ("010110001111", "")]

def shape118 : Shape := shape "10011110001101011" [("110001101011", "011011011011"), ("011011011011", "")]

def shape131 : Shape := shape "100100100100100100100" [("100100100100", "00101001110000"), ("101001110000", "")]

def shape145 : Shape := shape "00010100001" [("110010100001", "001001001001"), ("001001001001", "")]

def shape57 : Shape := shape "0000000000" [("000", "10010010010"), ("010", "10110110110"), ("110", "000000000"), ("000", "")]

def shape99 : Shape := shape "11111111111" [("111", "01101101101"), ("101", "001001001001"), ("001", "111111111"), ("111", "")]

def shape109 : Shape := shape "010001010111110001" [("010111110001", "111101010001"), ("111101010001", "0")]

def shape3 : Shape := shape "1111111111" [("111", "00111"), ("1", "")]

/-- 規則 62、行を 2 進数として読んだ値。OEIS A266810
Empirical g.f.: (1+3*x-3*x^2+3*x^3-36*x^4+40*x^5-56*x^6) / ((1-x)*(1+x)*(1-2*x)*(1-4*x)*(1+x^2)*(1+2*x+4*x^2)). -/
theorem A266810 : GF (fun n => (value 2 (row 62 n) : Int)) [1, 3, -3, 3, -36, 40, -56]
    (prod [[1, -1], [1, 1], [1, -2], [1, -4], [1, 0, 1], [1, 2, 4]]) :=
  gf_value 62 2 12 15 1 shape62 _ _ (by decide)
example : terms 62 (fun x => (value 2 x : Int)) 25 = [1, 7, 25, 111, 433, 1751, 7033, 28047, 112305, 449495, 1797241, 7189903, 28761777, 115041239, 460172409, 1840706959, 7362780849, 29451183063, 117804870777, 471219107215, 1884876906161, 7539508732887, 30158031924345, 120632131515791, 482528534929073] := by decide

/-- 規則 118、行をそのまま並べた数(10 進で読む)。OEIS A267275
Empirical g.f.: (1 +110*x +9900*x^2 +1100000*x^3 -1210000*x^4 -8900000*x^5 -1091000000*x^6) / ((1 -x)*(1 -10*x)*(1 -100*x)*(1 +100*x)*(1 +10*x +100*x^2)*(1 +10000*x^2)). -/
theorem A267275 : GF (fun n => (value 10 (row 118 n) : Int)) [1, 110, 9900, 1100000, -1210000, -8900000, -1091000000]
    (prod [[1, -1], [1, -10], [1, -100], [1, 100], [1, 10, 100], [1, 0, 10000]]) :=
  gf_value 118 10 12 14 1 shape118 _ _ (by decide)
example : terms 118 (fun x => (value 10 x : Int)) 15 = [1, 111, 10011, 1111011, 100011011, 11101011011, 1001111011011, 111100011011011, 10001101011011011, 1110101111011011011, 100111100011011011011, 11110001101011011011011, 1000110101111011011011011, 111010111100011011011011011, 10011110001101011011011011011] := by decide

/-- 規則 118、行を 2 進数として読んだ値。OEIS A267276
Empirical g.f.: (1+6*x+12*x^2+96*x^3-144*x^4-32*x^5-704*x^6) / ((1-x)*(1-2*x)*(1-4*x)*(1+4*x)*(1+2*x+4*x^2)*(1+16*x^2)). -/
theorem A267276 : GF (fun n => (value 2 (row 118 n) : Int)) [1, 6, 12, 96, -144, -32, -704]
    (prod [[1, -1], [1, -2], [1, -4], [1, 4], [1, 2, 4], [1, 0, 16]]) :=
  gf_value 118 2 12 14 1 shape118 _ _ (by decide)
example : terms 118 (fun x => (value 2 x : Int)) 25 = [1, 7, 19, 123, 283, 1883, 5083, 30939, 72411, 483035, 1296091, 7919323, 18544347, 123614939, 331790043, 2027402971, 4747015899, 31645349595, 84938700507, 519012464347, 1215235471067, 8101213091547, 21744285759195, 132867186079451, 311100309354203] := by decide

/-- 規則 131、行をそのまま並べた数(10 進で読む)。OEIS A267449
Empirical g.f.: (1+10*x^2-1000*x^3+109*x^4-11000*x^5+1100*x^6-119000*x^7+900000*x^8) / ((1-x)*(1+x)*(1-10*x)*(1-100*x)*(1+x^2)*(1+10*x+100*x^2)). -/
theorem A267449 : GF (fun n => (value 10 (row 131 n) : Int)) [1, 0, 10, -1000, 109, -11000, 1100, -119000, 900000]
    (prod [[1, -1], [1, 1], [1, -10], [1, -100], [1, 0, 1], [1, 10, 100]]) :=
  gf_value 131 10 12 17 1 shape131 _ _ (by decide)
example : terms 131 (fun x => (value 10 x : Int)) 15 = [1, 100, 10010, 1001000, 100100110, 10010010000, 1001001001110, 100100100101000, 10010010010000110, 1001001001001110000, 100100100100101001110, 10010010010010000101000, 1001001001001001110000110, 100100100100100101001110000, 10010010010010010000101001110] := by decide

/-- 規則 131、行を 2 進数として読んだ値。OEIS A267450
Empirical g.f.: (1+2*x^2-8*x^3+5*x^4-24*x^5+12*x^6-56*x^7+32*x^8) / ((1-x)*(1+x)*(1-2*x)*(1-4*x)*(1+x^2)*(1+2*x+4*x^2)). -/
theorem A267450 : GF (fun n => (value 2 (row 131 n) : Int)) [1, 0, 2, -8, 5, -24, 12, -56, 32]
    (prod [[1, -1], [1, 1], [1, -2], [1, -4], [1, 0, 1], [1, 2, 4]]) :=
  gf_value 131 2 12 17 1 shape131 _ _ (by decide)
example : terms 131 (fun x => (value 2 x : Int)) 25 = [1, 4, 18, 72, 294, 1168, 4686, 18728, 74886, 299632, 1198414, 4793384, 19174278, 76696176, 306782542, 1227136040, 4908536710, 19634129520, 78536565070, 314146200616, 1256584663942, 5026339031664, 20105355649358, 80421421489192, 321685688963974] := by decide

/-- 規則 145、行をそのまま並べた数(10 進で読む)。OEIS A262859
Empirical g.f.: (1 +1000*x^2 -1000*x^3 -89000000*x^4 -11000000*x^5 +11000000000*x^6 +79000000000*x^7 -90000000000*x^8) / ((1 -x)*(1 -10*x)*(1 -100*x)*(1 +100*x)*(1 +10*x +100*x^2)*(1 +10000*x^2)). -/
theorem A262859 : GF (fun n => (value 10 (row 145 n) : Int)) [1, 0, 1000, -1000, -89000000, -11000000, 11000000000, 79000000000, -90000000000]
    (prod [[1, -1], [1, -10], [1, -100], [1, 100], [1, 10, 100], [1, 0, 10000]]) :=
  gf_value 145 10 12 11 1 shape145 _ _ (by decide)
example : terms 145 (fun x => (value 10 x : Int)) 16 = [1, 1, 1001, 1001, 11001001, 1001001, 111001001001, 101001001001, 1100001001001001, 111001001001001, 11100101001001001001, 10100001001001001001, 110000111001001001001001, 11100101001001001001001, 1110010100001001001001001001, 1010000111001001001001001001] := by decide

/-- 規則 145、行を 2 進数として読んだ値。OEIS A262860
Empirical g.f.: (1 +8*x^2 -8*x^3 -64*x^4 -192*x^5 +1536*x^6 -512*x^7 -1024*x^8) / ((1 -x)*(1 -2*x)*(1 -4*x)*(1 +4*x)*(1 +2*x +4*x^2)*(1 +16*x^2)). -/
theorem A262860 : GF (fun n => (value 2 (row 145 n) : Int)) [1, 0, 8, -8, -64, -192, 1536, -512, -1024]
    (prod [[1, -1], [1, -2], [1, -4], [1, 4], [1, 2, 4], [1, 0, 16]]) :=
  gf_value 145 2 12 11 1 shape145 _ _ (by decide)
example : terms 145 (fun x => (value 2 x : Int)) 26 = [1, 1, 9, 9, 201, 73, 3657, 2633, 49737, 29257, 938569, 660041, 12816969, 7508553, 240161353, 169644617, 3281293897, 1921290825, 61486699081, 43430220361, 840004047433, 491893592649, 15740604551753, 11118078890569, 215041381274185, 125924836414025] := by decide

/-- 規則 57、行をそのまま並べた数(10 進で読む)。OEIS A266673
Empirical g.f.: (1 +x -10001*x^2 +989000*x^3 -1000000*x^5 -899991000*x^6 +10000000*x^7 +10911000000*x^8 -20000000000*x^10) / ((1 -x)*(1 +x)*(1 -10*x)*(1 -100*x)*(1 +100*x)*(1 -10*x^2)*(1 +10*x +100*x^2)*(1 -1000*x^2)). -/
theorem A266673 : GF (fun n => (value 10 (row 57 n) : Int)) [1, 1, -10001, 989000, 0, -1000000, -899991000, 10000000, 10911000000, 0, -20000000000]
    (prod [[1, -1], [1, 1], [1, -10], [1, -100], [1, 100], [1, 0, -10], [1, 10, 100], [1, 0, -1000]]) :=
  gf_value 57 10 6 20 2 shape57 _ _ (by decide)
example : terms 57 (fun x => (value 10 x : Int)) 16 = [1, 1, 1010, 1001011, 1001100, 11001010111, 1001011000, 111001001101111, 1001010110000, 1111001001011011111, 1001001101100000, 11111001001010110111111, 1001001011011000000, 111111001001001101101111111, 1001001010110110000000, 1111111001001001011011011111111] := by decide

/-- 規則 57、行を 2 進数として読んだ値。OEIS A266674
Empirical g.f.: (1 +x -17*x^2 +40*x^3 -64*x^5 -248*x^6 +128*x^7 +1472*x^8 -2048*x^10) / ((1 -x)*(1 +x)*(1 -2*x)*(1 -4*x)*(1 +4*x)*(1 -2*x^2)*(1 +2*x +4*x^2)*(1 -8*x^2)). -/
theorem A266674 : GF (fun n => (value 2 (row 57 n) : Int)) [1, 1, -17, 40, 0, -64, -248, 128, 1472, 0, -2048]
    (prod [[1, -1], [1, 1], [1, -2], [1, -4], [1, 4], [1, 0, -2], [1, 2, 4], [1, 0, -8]]) :=
  gf_value 57 2 6 20 2 shape57 _ _ (by decide)
example : terms 57 (fun x => (value 2 x : Int)) 27 = [1, 1, 10, 75, 76, 1623, 600, 29295, 4784, 496351, 37728, 8164799, 300736, 132422527, 2403712, 2133112575, 19192576, 34244750847, 153466368, 548835613695, 1227582464, 8788730820607, 9818265600, 140678589542399, 78541336576, 2251328604004351, 628321116160] := by decide

/-- 規則 99、行をそのまま並べた数(10 進で読む)。OEIS A267127
Empirical g.f.: (1 +100*x -10001*x^2 -1099*x^3 -10000*x^5 -899991000*x^6 +10000000*x^7 +10911000000*x^8 -20000000000*x^10) / ((1 -x)*(1 +x)*(1 -10*x)*(1 -100*x)*(1 +100*x)*(1 -10*x^2)*(1 +10*x +100*x^2)*(1 -1000*x^2)). -/
theorem A267127 : GF (fun n => (value 10 (row 99 n) : Int)) [1, 100, -10001, -1099, 0, -10000, -899991000, 10000000, 10911000000, 0, -20000000000]
    (prod [[1, -1], [1, 1], [1, -10], [1, -100], [1, 100], [1, 0, -10], [1, 10, 100], [1, 0, -1000]]) :=
  gf_value 99 10 6 21 2 shape99 _ _ (by decide)
example : terms 99 (fun x => (value 10 x : Int)) 16 = [1, 100, 1010, 1101001, 1100100, 11101010011, 1101001000, 111101100100111, 1101010010000, 1111101101001001111, 1101100100100000, 11111101101010010011111, 1101101001001000000, 111111101101100100100111111, 1101101010010010000000, 1111111101101101001001001111111] := by decide

/-- 規則 99、行を 2 進数として読んだ値。OEIS A267128
Empirical g.f.: (1 +4*x -17*x^2 -11*x^3 -16*x^5 -248*x^6 +128*x^7 +1472*x^8 -2048*x^10) / ((1 -x)*(1 +x)*(1 -2*x)*(1 -4*x)*(1 +4*x)*(1 -2*x^2)*(1 +2*x +4*x^2)*(1 -8*x^2)). -/
theorem A267128 : GF (fun n => (value 2 (row 99 n) : Int)) [1, 4, -17, -11, 0, -16, -248, 128, 1472, 0, -2048]
    (prod [[1, -1], [1, 1], [1, -2], [1, -4], [1, 4], [1, 0, -2], [1, 2, 4], [1, 0, -8]]) :=
  gf_value 99 2 6 21 2 shape99 _ _ (by decide)
example : terms 99 (fun x => (value 2 x : Int)) 27 = [1, 4, 10, 105, 100, 1875, 840, 31527, 6800, 514639, 55584, 8311967, 447040, 133613887, 3581056, 2142671487, 28723456, 34321278207, 229937664, 549448731135, 1839801344, 8793637557247, 14723205120, 140717847029759, 117795229696, 2251642721423359, 942381015040] := by decide

/-- 規則 109、行をそのまま並べた数(10 進で読む)。OEIS A267206
Empirical g.f.: (1 +20*x +11311*x^2 +212120*x^3 +13121310*x^4 +131213100*x^5 +1212121000*x^6 +1121100000*x^7 +100000000*x^8 -111000000000*x^10) / ((1 -x)*(1 +x)*(1 -100*x)*(1 +100*x)*(1 +x^2)*(1 +10*x +100*x^2)*(1 +10000*x^2)). -/
theorem A267206 : GF (fun n => (value 10 (row 109 n) : Int)) [1, 20, 11311, 212120, 13121310, 131213100, 1212121000, 1121100000, 100000000, 0, -111000000000]
    (prod [[1, -1], [1, 1], [1, -100], [1, 100], [1, 0, 1], [1, 10, 100], [1, 0, 10000]]) :=
  gf_value 109 10 12 15 1 shape109 _ _ (by decide)
example : terms 109 (fun x => (value 10 x : Int)) 15 = [1, 10, 11111, 100010, 111010111, 1011111010, 1111100011111, 10001010100010, 11101011111010111, 101111100011111010, 111110001010100011111, 1000101011111010100010, 1110101111100011111010111, 10111110001010100011111010, 11111000101011111010100011111] := by decide

/-- 規則 109、行を 2 進数として読んだ値。OEIS A267207
Empirical g.f.: (1 +4*x +39*x^2 +104*x^3 +406*x^4 +812*x^5 +1352*x^6 +1120*x^7 +256*x^8 -3584*x^10) / ((1 -x)*(1 +x)*(1 -4*x)*(1 +4*x)*(1 +x^2)*(1 +2*x +4*x^2)*(1 +16*x^2)). -/
theorem A267207 : GF (fun n => (value 2 (row 109 n) : Int)) [1, 4, 39, 104, 406, 812, 1352, 1120, 256, 0, -3584]
    (prod [[1, -1], [1, 1], [1, -4], [1, 4], [1, 0, 1], [1, 2, 4], [1, 0, 16]]) :=
  gf_value 109 2 12 15 1 shape109 _ _ (by decide)
example : terms 109 (fun x => (value 2 x : Int)) 25 = [1, 2, 31, 34, 471, 762, 7967, 8866, 120791, 194810, 2037023, 2277026, 30918615, 49850618, 521532703, 582893218, 7914997719, 12762196218, 133512164639, 149219327650, 2026242918359, 3267120572666, 34179103454495, 38200175902370, 518718173824983] := by decide

/-- 規則 3、0 段目から n 段目までの OFF のマスの合計。OEIS A266074
Empirical g.f.: (2*(-x - 2*x^2 + x^3))/((-1 + x)^3*(1 + x)^2).
(分子と分母の両方に -1 を掛けて、分母の定数項を 1 にしてある) -/
theorem A266074 : GF (total fun n => (count false (row 3 n) : Int)) [0, 2, 4, -2]
    (prod [[1, -1], [1, -1], [1, -1], [1, 1], [1, 1]]) :=
  gf_total _ _ _ (gf_count 3 false 2 7 2 shape3 _ _ (by decide))
example : (List.range 53).map (total fun n => (terms 3 (fun x => (count false x : Int)) 53).getD n 0)
    = [0, 2, 6, 8, 16, 18, 30, 32, 48, 50, 70, 72, 96, 98, 126, 128, 160, 162, 198, 200, 240, 242, 286, 288, 336, 338, 390, 392, 448, 450, 510, 512, 576, 578, 646, 648, 720, 722, 798, 800, 880, 882, 966, 968, 1056, 1058, 1150, 1152, 1248, 1250, 1350, 1352, 1456] := by decide

/-! ## 9. 規則 3 の「OFF のマスの合計」　OEIS A266074 -/

/-- 規則 3 の行にある OFF のマスは、奇数段で 2 個、偶数段で 2n 個。 -/
theorem off3 (n : Nat) : count false (row 3 n) = if n % 2 = 1 then 2 else 2 * n := by
  by_cases h : n < 7
  · have hs := scan_ok 3 (fun x => (count false x : Int)) 7 0 n h
    rw [row_zero, Nat.zero_add] at hs
    have : ∀ m, m < 7 → (scan 3 (fun x => (count false x : Int)) 7 [true] (bg 3 0)).getD m 0
        = ((if m % 2 = 1 then 2 else 2 * m : Nat) : Int) := by decide
    have h2 := this n h
    rw [hs] at h2
    exact Int.ofNat.inj h2
  · have hl : ∃ l, shapesOf 3 2 7 (shape3) = some l ∧ l.map (fun x => (count false x.1 + (cnt false x.2).1, (cnt false x.2).2))
        = [(2, 0), (16, 4)] := by
      refine ⟨_, rfl, ?_⟩; decide
    obtain ⟨l, h1, h2⟩ := hl
    obtain ⟨hlen, hrow⟩ := shapesOf_ok 3 2 7 _ l h1
    have hr := hrow ((n - 7) / 2) ((n - 7) % 2) (by omega)
    have e : 7 + 2 * ((n - 7) / 2) + (n - 7) % 2 = n := by omega
    rw [e] at hr
    rw [hr, ev, count_append, cnt_ok]
    match l, hlen, h2 with
    | [x, y], _, h2 =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h2
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h2
      rcases Nat.mod_two_eq_zero_or_one (n - 7) with hm | hm
      · rw [hm]
        simp only [List.getD_cons_zero, a2]
        rw [if_pos (by omega)]; omega
      · rw [hm]
        simp only [List.getD_cons_succ, List.getD_cons_zero, b2]
        rw [if_neg (by omega)]; omega

theorem total3 (n : Nat) : 4 * total (fun k => (count false (row 3 k) : Int)) n
    = if n % 2 = 0 then 2 * ((n : Int) * n) + 8 * n else 2 * ((n : Int) * n) + 4 * n + 2 := by
  induction n with
  | zero => simp [total, off3]
  | succ n ih =>
    have e : ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) = (n : Int) * n + 2 * n + 1 := by
      rw [Int.natCast_add, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [total, Int.mul_add, ih, off3, e]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos h, if_pos (by omega), if_neg (by omega)]; omega
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

theorem neg_one_pow (n : Nat) : (-1 : Int) ^ n = if n % 2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]; rfl

/-- A266074 の一般項。OEIS の式: a(n) = 1/4*(2*n^2 + 2*(-1)^n*n + 6*n - (-1)^n + 1) -/
theorem A266074_closed (n : Nat) : 4 * total (fun k => (count false (row 3 k) : Int)) n
    = 2 * (n : Int) ^ 2 + 2 * (-1) ^ n * n + 6 * n - (-1) ^ n + 1 := by
  have e : (n : Int) ^ 2 = n * n := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [total3, neg_one_pow, e]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h, if_pos h]; omega
  · rw [if_neg (by omega), if_neg (by omega)]; omega

/-! ## 10. ライフゲームと規則 22　OEIS A266382 の観察 -/

/-- ライフゲームの 1 手。周り 8 マスの ON が 3 個なら ON、2 個ならそのまま、ほかは OFF。 -/
def lifeStep (g : Int → Int → Bool) (x y : Int) : Bool :=
  let n := (g (x - 1) (y - 1)).toNat + (g x (y - 1)).toNat + (g (x + 1) (y - 1)).toNat
    + (g (x - 1) y).toNat + (g (x + 1) y).toNat
    + (g (x - 1) (y + 1)).toNat + (g x (y + 1)).toNat + (g (x + 1) (y + 1)).toNat
  decide (n = 3) || (g x y && decide (n = 2))

/-- 左右に無限に続く 1 本の ON の線から始めたライフゲーム。 -/
def life : Nat → Int → Int → Bool
  | 0, _, y => decide (y = 0)
  | t + 1, x, y => lifeStep (life t) x y

/-- どの時刻でも、横の線ごとに全部 ON か全部 OFF で、上下の並びは規則 22 の行と同じ。 -/
theorem A266382_life (t : Nat) (x y : Int) : life t x y = cell 22 t y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    simp only [life, lifeStep, cell, ih]
    generalize cell 22 t (y - 1) = a
    generalize cell 22 t y = b
    generalize cell 22 t (y + 1) = c
    revert a b c; decide

/-! ## 11. 256 規則のうち 219 規則の型

(規則番号, 周期 p, 始まりの段 T, 型)。T + p·s 段目の行が、型の s 番目の語になる。
残りの 37 規則は、周期 24 以下のこの形の型が見つからなかった。

  入れ子(フラクタル)の模様 24 規則(v0.11 で証明):
    18 22 26 60 82 90 102 105 126 129 146 150 153 154 161 165 167 169 181 182 195 210 218 225
  3100 段目から先が前の段の写しになる 4 規則(v0.11 で証明):
    110 124 137 193
  型が見つかっていない 9 規則:
    30 45 73 75 86 89 101 135 149
    このうち 73 以外の 8 規則には、どの周期でもこの形の型がない(v0.11 の no_walk_8.lean で証明) -/

def catalogue : List (Nat × Nat × Nat × Shape) := [
  (0, 1, 1, shape "000" [("00", "")]),
  (1, 2, 3, shape "11" [("11", "00011"), ("11", "")]),
  (2, 1, 1, shape "100" [("00", "")]),
  (3, 2, 7, shape "1111111111" [("111", "00111"), ("1", "")]),
  (4, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (5, 2, 3, shape "11" [("11", "01011"), ("11", "")]),
  (6, 2, 2, shape "10000" [("0000", "")]),
  (7, 2, 2, shape "00000" [("0000", "")]),
  (8, 1, 1, shape "000" [("00", "")]),
  (9, 2, 4, shape "0000" [("0000", "11101")]),
  (10, 1, 1, shape "100" [("00", "")]),
  (11, 2, 1, shape "1" [("1111", "00")]),
  (12, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (13, 2, 1, shape "" [("11", "010"), ("10", "")]),
  (14, 1, 2, shape "11000" [("00", "")]),
  (15, 2, 0, shape "" [("0000", "1")]),
  (16, 1, 0, shape "" [("00", "1")]),
  (17, 2, 2, shape "0" [("0", "1000"), ("000", "")]),
  (19, 2, 2, shape "00000" [("0000", "")]),
  (20, 2, 0, shape "" [("0000", "1")]),
  (21, 2, 2, shape "00000" [("0000", "")]),
  (23, 2, 1, shape "111" [("1111", "")]),
  (24, 1, 0, shape "" [("00", "1")]),
  (25, 2, 6, shape "00000" [("000", "11101000"), ("0", "")]),
  (27, 2, 6, shape "000000000" [("000", "1000"), ("0", "")]),
  (28, 2, 2, shape "00" [("00", "101"), ("01", "")]),
  (29, 2, 2, shape "00" [("00", "100"), ("00", "")]),
  (31, 2, 1, shape "111" [("1111", "")]),
  (32, 1, 1, shape "000" [("00", "")]),
  (33, 2, 3, shape "11" [("11", "00011"), ("11", "")]),
  (34, 1, 1, shape "100" [("00", "")]),
  (35, 2, 7, shape "1111111111" [("111", "00111"), ("1", "")]),
  (36, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (37, 2, 5, shape "111" [("11", "00000111"), ("11", "")]),
  (38, 2, 2, shape "10000" [("0000", "")]),
  (39, 2, 7, shape "11111111111" [("111", "0111"), ("1", "")]),
  (40, 1, 1, shape "000" [("00", "")]),
  (41, 4, 0, shape "" [("00000000", "1")]),
  (42, 1, 1, shape "100" [("00", "")]),
  (43, 2, 1, shape "1" [("1111", "00")]),
  (44, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (46, 1, 2, shape "11000" [("00", "")]),
  (47, 2, 2, shape "000" [("0000", "11")]),
  (48, 1, 0, shape "" [("00", "1")]),
  (49, 2, 2, shape "0" [("0", "1000"), ("000", "")]),
  (50, 1, 0, shape "1" [("01", "")]),
  (51, 2, 3, shape "111" [("11", "0111"), ("11", "")]),
  (52, 2, 0, shape "" [("0000", "1")]),
  (53, 2, 2, shape "0" [("0", "1000"), ("000", "")]),
  (54, 2, 0, shape "1" [("0001", "")]),
  (55, 2, 1, shape "111" [("1111", "")]),
  (56, 1, 0, shape "" [("00", "1")]),
  (57, 6, 20, shape "0000000000" [("000", "10010010010"), ("010", "10110110110"), ("110", "000000000"), ("000", "")]),
  (58, 1, 0, shape "1" [("01", "")]),
  (59, 2, 6, shape "00000000" [("000", "11000"), ("0", "")]),
  (61, 2, 5, shape "11" [("1", "010001111"), ("111", "")]),
  (62, 12, 15, shape "11011011011011011" [("011011011011", "11010110001111"), ("010110001111", "")]),
  (63, 2, 1, shape "111" [("1111", "")]),
  (64, 1, 1, shape "000" [("00", "")]),
  (65, 2, 4, shape "101110000" [("0000", "")]),
  (66, 1, 1, shape "100" [("00", "")]),
  (67, 2, 5, shape "111" [("1", "00001011"), ("111", "")]),
  (68, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (69, 2, 4, shape "101010" [("10", "000"), ("00", "")]),
  (70, 2, 3, shape "11010" [("10", "00"), ("00", "")]),
  (71, 2, 3, shape "1111" [("11", "011"), ("11", "")]),
  (72, 1, 1, shape "000" [("00", "")]),
  (74, 1, 1, shape "100" [("00", "")]),
  (76, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (77, 2, 0, shape "1" [("0101", "")]),
  (78, 2, 3, shape "11010" [("10", "00"), ("00", "")]),
  (79, 2, 2, shape "00" [("00", "101"), ("01", "")]),
  (80, 1, 0, shape "" [("00", "1")]),
  (81, 2, 2, shape "11000" [("0000", "")]),
  (83, 2, 2, shape "0" [("0", "1000"), ("000", "")]),
  (84, 1, 1, shape "0" [("00", "11")]),
  (85, 2, 1, shape "011" [("1111", "")]),
  (87, 2, 1, shape "111" [("1111", "")]),
  (88, 1, 0, shape "" [("00", "1")]),
  (91, 2, 4, shape "00" [("00", "1111100"), ("00", "")]),
  (92, 2, 3, shape "000" [("00", "101"), ("01", "1")]),
  (93, 2, 3, shape "0101" [("01", "111"), ("11", "")]),
  (94, 2, 2, shape "1101" [("0101", "1")]),
  (95, 2, 1, shape "111" [("1111", "")]),
  (96, 1, 1, shape "000" [("00", "")]),
  (97, 4, 3, shape "0010011" [("11111111", "")]),
  (98, 1, 1, shape "100" [("00", "")]),
  (99, 6, 21, shape "11111111111" [("111", "01101101101"), ("101", "001001001001"), ("001", "111111111"), ("111", "")]),
  (100, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (103, 2, 7, shape "1111111" [("111", "00010111"), ("1", "")]),
  (104, 1, 1, shape "000" [("00", "")]),
  (106, 1, 1, shape "100" [("00", "")]),
  (107, 4, 7, shape "111111" [("11111111", "011111110")]),
  (108, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (109, 12, 15, shape "010001010111110001" [("010111110001", "111101010001"), ("111101010001", "0")]),
  (111, 2, 5, shape "111111" [("1111", "00010")]),
  (112, 1, 0, shape "" [("00", "1")]),
  (113, 2, 2, shape "11000" [("0000", "")]),
  (114, 1, 0, shape "1" [("01", "")]),
  (115, 2, 2, shape "0" [("0", "1100"), ("000", "")]),
  (116, 1, 1, shape "0" [("00", "11")]),
  (117, 2, 2, shape "11000" [("0000", "")]),
  (118, 12, 14, shape "10011110001101011" [("110001101011", "011011011011"), ("011011011011", "")]),
  (119, 2, 1, shape "111" [("1111", "")]),
  (120, 1, 0, shape "" [("00", "1")]),
  (121, 4, 7, shape "011111110111111" [("11111111", "")]),
  (122, 1, 0, shape "1" [("01", "")]),
  (123, 2, 4, shape "000" [("00", "111000"), ("00", "")]),
  (125, 2, 5, shape "01000111111" [("1111", "")]),
  (127, 2, 1, shape "111" [("1111", "")]),
  (128, 1, 1, shape "000" [("00", "")]),
  (130, 1, 1, shape "100" [("00", "")]),
  (131, 12, 17, shape "100100100100100100100" [("100100100100", "00101001110000"), ("101001110000", "")]),
  (132, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (133, 2, 2, shape "0010" [("1010", "0")]),
  (134, 2, 2, shape "10000" [("0000", "")]),
  (136, 1, 1, shape "000" [("00", "")]),
  (138, 1, 1, shape "100" [("00", "")]),
  (139, 1, 2, shape "10011" [("11", "")]),
  (140, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (141, 2, 4, shape "0010101" [("01", "11"), ("11", "")]),
  (142, 1, 2, shape "11000" [("00", "")]),
  (143, 1, 3, shape "1100111" [("11", "")]),
  (144, 1, 0, shape "" [("00", "1")]),
  (145, 12, 11, shape "00010100001" [("110010100001", "001001001001"), ("001001001001", "")]),
  (147, 2, 1, shape "101" [("1101", "")]),
  (148, 2, 0, shape "" [("0000", "1")]),
  (151, 1, 1, shape "111" [("11", "")]),
  (152, 1, 0, shape "" [("00", "1")]),
  (155, 2, 2, shape "10011" [("1111", "")]),
  (156, 2, 2, shape "00" [("00", "101"), ("01", "")]),
  (157, 2, 2, shape "001" [("01", "11"), ("11", "")]),
  (158, 2, 1, shape "111" [("0011", "")]),
  (159, 1, 1, shape "111" [("11", "")]),
  (160, 1, 1, shape "000" [("00", "")]),
  (162, 1, 1, shape "100" [("00", "")]),
  (163, 1, 2, shape "10010" [("10", "")]),
  (164, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (166, 2, 2, shape "10000" [("0000", "")]),
  (168, 1, 1, shape "000" [("00", "")]),
  (170, 1, 1, shape "100" [("00", "")]),
  (171, 1, 2, shape "10011" [("11", "")]),
  (172, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (173, 1, 2, shape "01111" [("11", "")]),
  (174, 1, 2, shape "11000" [("00", "")]),
  (175, 1, 2, shape "11011" [("11", "")]),
  (176, 1, 0, shape "" [("00", "1")]),
  (177, 1, 1, shape "0" [("10", "01")]),
  (178, 1, 0, shape "1" [("01", "")]),
  (179, 1, 1, shape "101" [("01", "")]),
  (180, 2, 0, shape "" [("0000", "1")]),
  (183, 1, 1, shape "111" [("11", "")]),
  (184, 1, 0, shape "" [("00", "1")]),
  (185, 1, 2, shape "01011" [("11", "")]),
  (186, 1, 0, shape "1" [("01", "")]),
  (187, 1, 2, shape "10111" [("11", "")]),
  (188, 4, 5, shape "00000" [("0000", "110111"), ("0111", "")]),
  (189, 1, 1, shape "011" [("11", "")]),
  (190, 2, 0, shape "1" [("1101", "")]),
  (191, 1, 1, shape "111" [("11", "")]),
  (192, 1, 1, shape "000" [("00", "")]),
  (194, 1, 1, shape "100" [("00", "")]),
  (196, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (197, 2, 2, shape "1" [("11", "010"), ("10", "0")]),
  (198, 2, 3, shape "11010" [("10", "00"), ("00", "")]),
  (199, 2, 3, shape "1111" [("11", "010"), ("10", "")]),
  (200, 1, 1, shape "000" [("00", "")]),
  (201, 2, 4, shape "111" [("11", "010111"), ("11", "")]),
  (202, 1, 1, shape "100" [("00", "")]),
  (203, 1, 2, shape "11" [("1", "011"), ("1", "")]),
  (204, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (205, 1, 3, shape "11" [("1", "01011"), ("1", "")]),
  (206, 1, 2, shape "111" [("1", "00"), ("0", "")]),
  (207, 1, 3, shape "1111" [("1", "011"), ("1", "")]),
  (208, 1, 0, shape "" [("00", "1")]),
  (209, 1, 1, shape "" [("11", "001")]),
  (211, 2, 1, shape "1" [("1111", "01")]),
  (212, 1, 1, shape "0" [("00", "11")]),
  (213, 1, 2, shape "1" [("11", "0011")]),
  (214, 2, 1, shape "11" [("0011", "1")]),
  (215, 1, 1, shape "111" [("11", "")]),
  (216, 1, 0, shape "" [("00", "1")]),
  (217, 1, 2, shape "11" [("1", "011"), ("1", "")]),
  (219, 1, 2, shape "11" [("1", "011"), ("1", "")]),
  (220, 1, 1, shape "0" [("0", "11"), ("1", "")]),
  (221, 1, 1, shape "" [("1", "011"), ("1", "")]),
  (222, 1, 1, shape "111" [("11", "")]),
  (223, 1, 1, shape "111" [("11", "")]),
  (224, 1, 1, shape "000" [("00", "")]),
  (226, 1, 1, shape "100" [("00", "")]),
  (227, 1, 2, shape "11" [("11", "010")]),
  (228, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (229, 1, 2, shape "1111" [("11", "0")]),
  (230, 4, 5, shape "111011" [("1011", "00000"), ("0000", "")]),
  (231, 1, 1, shape "11" [("11", "0")]),
  (232, 1, 1, shape "000" [("00", "")]),
  (233, 1, 4, shape "111111111" [("11", "")]),
  (234, 1, 1, shape "100" [("00", "")]),
  (235, 1, 3, shape "1111111" [("11", "")]),
  (236, 1, 2, shape "00" [("0", "100"), ("0", "")]),
  (237, 1, 2, shape "11111" [("11", "")]),
  (238, 1, 2, shape "111" [("1", "00"), ("0", "")]),
  (239, 1, 2, shape "11111" [("11", "")]),
  (240, 1, 0, shape "" [("00", "1")]),
  (241, 1, 1, shape "" [("11", "001")]),
  (242, 1, 0, shape "1" [("01", "")]),
  (243, 1, 1, shape "1" [("11", "01")]),
  (244, 1, 1, shape "0" [("00", "11")]),
  (245, 1, 1, shape "" [("11", "011")]),
  (246, 2, 1, shape "111" [("0111", "")]),
  (247, 1, 1, shape "111" [("11", "")]),
  (248, 1, 0, shape "" [("00", "1")]),
  (249, 1, 3, shape "1111111" [("11", "")]),
  (250, 1, 0, shape "1" [("01", "")]),
  (251, 1, 2, shape "11111" [("11", "")]),
  (252, 1, 1, shape "0" [("0", "11"), ("1", "")]),
  (253, 1, 2, shape "11111" [("11", "")]),
  (254, 1, 1, shape "111" [("11", "")]),
  (255, 1, 1, shape "111" [("11", "")])]

theorem catalogue_size : catalogue.length = 219 := by decide

theorem catalogue_ok : (catalogue.all fun c => (shapesOf c.1 c.2.1 c.2.2.1 c.2.2.2).isSome) = true := by decide

/-- 一覧のどの規則でも、T + p·s 段目の行は、どの s でも型の s 番目の語になる(T は型の始まる段、p は周期)。 -/
theorem catalogue_rows (c : Nat × Nat × Nat × Shape) (hc : c ∈ catalogue) (s : Nat) :
    row c.1 (c.2.2.1 + c.2.1 * s) = ev c.2.2.2 s :=
  row_shape _ _ _ _ (List.all_eq_true.mp catalogue_ok c hc) s

/-! ## 12. 使った公理の一覧　sorryAx が出なければ、証明に穴はない -/

#print axioms A266810
#print axioms A267275
#print axioms A267276
#print axioms A267449
#print axioms A267450
#print axioms A262859
#print axioms A262860
#print axioms A266673
#print axioms A266674
#print axioms A267127
#print axioms A267128
#print axioms A267206
#print axioms A267207
#print axioms A266074
#print axioms A266074_closed
#print axioms A266382_life
#print axioms catalogue_rows

end Rows
