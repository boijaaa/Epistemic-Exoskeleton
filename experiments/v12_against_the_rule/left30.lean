/-
  規則 30 の左端から数えた列と、縮める見方の型

  ■ 証明していること
  1. left_never        規則 30 では、どんな段数 P を選んでも、P 段ごとのくり返しに落ち着かない「左の列」がある
  2. column_linear     p 段ごと・p マスごとに縮める見方の型があるとする。傾き s の列の中に p^k 段ごとの
                       くり返しに落ち着かないものがあれば、そういう列が真ん中から C·p^k 列目までに必ずある
  3. left_linear       だから、規則 30・86・135・149 に型があれば、規則 30 の左端から C·p^k 列目までに、
                       p^k 段ごとのくり返しに落ち着かない列がある(k は何でもよく、C は k によらない)
  4. slow_left_no_zoom 逆に、左の列のくり返しの伸び方が、列の番号に比べて遅すぎると分かれば、型はない

  ■ 証明していないこと
     左の列のくり返しが、この先もずっと「遅すぎる」こと。計算では、くり返しが初めて 32 段になるのは 87,867 列目、
     64 段になるのは 2,107,985,255 列目(README)。

  ■ 確かめ方
       lean left30.lean
     Lean 4.13.0。外部パッケージなし。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1 節の定義、4 節の Ev、6 節の left と、上に挙げた定理の文。

  ■ 出典
     1〜3 節は v0.11 の last_9.lean の 1〜3 節と同じ文。6 節の模様の端の補題も last_9.lean の 5 節から。
     左の列のくり返しがどこまでも長くなること(1 にあたる)は、Nersissian(2026)などが先に証明している。
-/

namespace Left

/-! ## 1. 定義 -/

/-- Wolfram の番号付け。左・中・右の 3 マスを 2 進数と見て、規則番号のその桁を次の状態にする。 -/
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが ON。 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-- 光の届いていない外側のマスの状態。 -/
def bg (R : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => rule R (bg R t) (bg R t) (bg R t)

/-- 表の 1 行。1 つの形について、
    next  1 段階縮めたとき、どの番号の形に移るか。段の桁が i、横の桁が j なら q * i + j 番目
    neg   いちばん上の段の、すぐ左のマス(横 -1)の色
    pos   いちばん上の段の、始めのマス(横 0)の色 -/
structure Row where
  next : List Nat
  neg : Bool
  pos : Bool

abbrev Table := List Row

def Table.row (A : Table) (s : Nat) : Row := A.getD s ⟨[], false, false⟩

def Table.go (A : Table) (q s i j : Nat) : Nat := (A.row s).next.getD (q * i + j) s

/-- 段 t を p 進数、横 y を q 進数で書き、下の桁から k 桁を 1 桁ずつ読む。
    読むたびに形を移り、読み終えた形の色を答える。 -/
def read (p q : Nat) (A : Table) : Nat → Nat → Nat → Int → Bool
  | 0, s, _, y => bif decide (y < 0) then (A.row s).neg else (A.row s).pos
  | k + 1, s, t, y => read p q A k (A.go q s (t % p) (y % q).toNat) (t / p) (y / q)

/-- 縮める見方の型。p 段ごと・q マスごとに縮め、見る枠を 1 段ごとに c マス動かす。
    段と横の位置を、それが収まる桁数 k のどれで読んでも、表の答えが模様の色に合う。 -/
def ZoomType (F : Nat → Int → Bool) (p q : Nat) (c : Int) : Prop :=
  ∃ A : Table, ∀ (k t : Nat) (y : Int), t < p ^ k → -(q ^ k : Nat) ≤ y → y < (q ^ k : Nat) →
    F t (y + c * t) = read p q A k 0 t y

/-! ## 2. 表を読む道具 -/

/-- 下から k 桁を読んだ後の形。 -/
def walk (p q : Nat) (A : Table) : Nat → Nat → Nat → Nat → Nat
  | 0, s, _, _ => s
  | k + 1, s, i, j => walk p q A k (A.go q s (i % p) (j % q)) (i / p) (j / q)

theorem pow_pos' {p : Nat} (hp : 2 ≤ p) (k : Nat) : 0 < p ^ k := Nat.pos_pow_of_pos k (by omega)

theorem div_lt_pow {p : Nat} (hp : 2 ≤ p) (k i : Nat) (hi : i < p ^ (k + 1)) : i / p < p ^ k := by
  rw [Nat.pow_succ] at hi
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hi

theorem read_split {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (A : Table) (n : Nat) :
    ∀ (k s i j t : Nat) (y : Int), i < p ^ k → j < q ^ k →
      read p q A (k + n) s (p ^ k * t + i) ((q ^ k : Nat) * y + j) = read p q A n (walk p q A k s i j) t y := by
  intro k
  induction k with
  | zero =>
    intro s i j t y hi hj
    have hi0 : i = 0 := by simp at hi; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi0; subst hj0
    simp [walk]
  | succ k ih =>
    intro s i j t y hi hj
    rw [show k + 1 + n = (k + n) + 1 by omega]
    show read p q A (k + n) (A.go q s ((p ^ (k + 1) * t + i) % p) (((q ^ (k + 1) : Nat) * y + j) % q).toNat)
        ((p ^ (k + 1) * t + i) / p) (((q ^ (k + 1) : Nat) * y + j) / q) = _
    have e1 : p ^ (k + 1) * t + i = p * (p ^ k * t) + i := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    have e2 : ((q ^ (k + 1) : Nat) : Int) * y + j = (j : Int) + (q : Int) * ((q ^ k : Nat) * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (q ^ k) q]
      simp only [Int.natCast_mul]
      rw [Int.mul_assoc]; omega
    have hq0 : (q : Int) ≠ 0 := by omega
    rw [e1, e2, Nat.mul_add_mod, Nat.mul_add_div (by omega), Int.add_mul_emod_self_left,
      Int.add_mul_ediv_left _ _ hq0, ← Int.ofNat_emod, ← Int.ofNat_ediv, Int.toNat_ofNat]
    have := ih (A.go q s (i % p) (j % q)) (i / p) (j / q) t y (div_lt_pow hp k i hi) (div_lt_pow hq k j hj)
    rw [Int.add_comm]
    exact this

theorem lt_pow {p : Nat} (hp : 2 ≤ p) : ∀ n : Nat, n < p ^ n
  | 0 => by rw [Nat.pow_zero]; decide
  | n + 1 => by
    have := lt_pow hp n
    rw [Nat.pow_succ]
    have : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left _ hp
    omega

/-- 表が正しければ、下から k 桁を読んだ後の形が、残りの部分の模様を決める。 -/
theorem kernel {F : Nat → Int → Bool} {p q : Nat} {c : Int} (hp : 2 ≤ p) (hq : 2 ≤ q) {A : Table}
    (hZ : ∀ (k t : Nat) (y : Int), t < p ^ k → -(q ^ k : Nat) ≤ y → y < (q ^ k : Nat) →
      F t (y + c * t) = read p q A k 0 t y)
    (k i j : Nat) (hi : i < p ^ k) (hj : j < q ^ k) (n t : Nat) (y : Int)
    (ht : t < p ^ n) (hy1 : -(q ^ n : Nat) ≤ y) (hy2 : y < (q ^ n : Nat)) :
    F (p ^ k * t + i) ((q ^ k : Nat) * y + j + c * ((p ^ k * t + i : Nat) : Int)) =
      read p q A n (walk p q A k 0 i j) t y := by
  rw [← read_split hp hq A n k 0 i j t y hi hj]
  apply hZ
  · rw [Nat.pow_add]
    have : p ^ k * t + i < p ^ k * (t + 1) := by rw [Nat.mul_succ]; omega
    have : p ^ k * (t + 1) ≤ p ^ k * p ^ n := Nat.mul_le_mul_left _ ht
    omega
  · have hQ : (0 : Int) ≤ (q ^ k : Nat) := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hy1 hQ
    rw [Int.mul_neg, ← Int.natCast_mul, ← Nat.pow_add] at h1
    omega
  · have hQ : (0 : Int) < (q ^ k : Nat) := by have := pow_pos' hq k; omega
    have h2 := Int.mul_le_mul_of_nonneg_left (show y + 1 ≤ (q ^ n : Nat) by omega) (Int.le_of_lt hQ)
    rw [Int.mul_add, Int.mul_one, ← Int.natCast_mul, ← Nat.pow_add] at h2
    omega

/-! ## 3. 形の番号には上限がある -/

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => a + sumL l

def bound : Table → Nat
  | [] => 0
  | r :: A => sumL r.next + bound A

theorem le_sumL {a : Nat} : ∀ {l : List Nat}, a ∈ l → a ≤ sumL l
  | [], h => absurd h (List.not_mem_nil a)
  | b :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [sumL]; omega
    · have := le_sumL h; simp only [sumL]; omega

theorem getD_cases {α : Type} (d : α) : ∀ (l : List α) (n : Nat), l.getD n d = d ∨ l.getD n d ∈ l
  | [], n => Or.inl List.getD_nil
  | a :: l, 0 => Or.inr (by rw [List.getD_cons_zero]; exact List.mem_cons_self _ _)
  | a :: l, n + 1 => by
    rw [List.getD_cons_succ]
    rcases getD_cases d l n with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem row_bound : ∀ (A : Table) (s : Nat), sumL (A.row s).next ≤ bound A := by
  intro A s
  rcases getD_cases (⟨[], false, false⟩ : Row) A s with h | h
  · simp only [Table.row, h, sumL]; omega
  · simp only [Table.row]
    generalize A.getD s ⟨[], false, false⟩ = r at h
    induction A with
    | nil => exact absurd h (List.not_mem_nil _)
    | cons r' A ih =>
      rcases List.mem_cons.mp h with rfl | h
      · simp only [bound]; omega
      · have := ih h; simp only [bound]; omega

theorem go_le (A : Table) (q s i j : Nat) (hs : s ≤ bound A) : A.go q s i j ≤ bound A := by
  unfold Table.go
  rcases getD_cases s (A.row s).next (q * i + j) with h | h
  · rw [h]; exact hs
  · exact Nat.le_trans (le_sumL h) (row_bound A s)

theorem walk_le (p q : Nat) (A : Table) : ∀ (k s i j : Nat), s ≤ bound A → walk p q A k s i j ≤ bound A
  | 0, _, _, _, hs => by rw [walk]; exact hs
  | k + 1, s, i, j, hs => walk_le p q A k _ _ _ (go_le A q s _ _ hs)

/-- 鳩の巣。n + 1 個の値が n 未満なら、どこかで等しい。 -/
theorem pigeon : ∀ (n : Nat) (f : Nat → Nat), (∀ k, k ≤ n → f k < n) → ∃ a b, a < b ∧ b ≤ n ∧ f a = f b
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | n + 1, f, h => by
    by_cases hv : ∃ a, a ≤ n ∧ f a = f (n + 1)
    · obtain ⟨a, ha, e⟩ := hv
      exact ⟨a, n + 1, by omega, Nat.le_refl _, e⟩
    · have hv' : ∀ a, a ≤ n → f a ≠ f (n + 1) := fun a ha e => hv ⟨a, ha, e⟩
      let g : Nat → Nat := fun k => if f k = n then f (n + 1) else f k
      have hg : ∀ k, k ≤ n → g k < n := by
        intro k hk
        have h1 := h k (by omega)
        have h2 := h (n + 1) (Nat.le_refl _)
        have h3 := hv' k hk
        simp only [g]
        split
        · next e =>
          have : f (n + 1) ≠ n := fun e2 => h3 (e.trans e2.symm)
          omega
        · next e => omega
      obtain ⟨a, b, hab, hb, e⟩ := pigeon n g hg
      refine ⟨a, b, hab, by omega, ?_⟩
      have ha' := hv' a (by omega)
      have hb' := hv' b hb
      simp only [g] at e
      split at e <;> split at e
      · next e1 e2 => exact e1.trans e2.symm
      · next e1 e2 => exact absurd e.symm hb'
      · next e1 e2 => exact absurd e ha'
      · exact e

/-- 形の番号が同じなら、残りの部分の模様は同じ。 -/
theorem same_shape {F : Nat → Int → Bool} {p q : Nat} {c : Int} (hp : 2 ≤ p) (hq : 2 ≤ q) {A : Table}
    (hZ : ∀ (k t : Nat) (y : Int), t < p ^ k → -(q ^ k : Nat) ≤ y → y < (q ^ k : Nat) →
      F t (y + c * t) = read p q A k 0 t y)
    {k i j k' i' j' : Nat} (hi : i < p ^ k) (hj : j < q ^ k) (hi' : i' < p ^ k') (hj' : j' < q ^ k')
    (e : walk p q A k 0 i j = walk p q A k' 0 i' j') (t : Nat) (y : Int) :
    F (p ^ k * t + i) ((q ^ k : Nat) * y + j + c * ((p ^ k * t + i : Nat) : Int)) =
      F (p ^ k' * t + i') ((q ^ k' : Nat) * y + j' + c * ((p ^ k' * t + i' : Nat) : Int)) := by
  let n := t + y.natAbs + 1
  have ht : t < p ^ n := Nat.lt_of_le_of_lt (by omega) (lt_pow hp n)
  have hy := lt_pow hq n
  have hy1 : -(q ^ n : Nat) ≤ y := by omega
  have hy2 : y < (q ^ n : Nat) := by omega
  rw [kernel hp hq hZ k i j hi hj n t y ht hy1 hy2, kernel hp hq hZ k' i' j' hi' hj' n t y ht hy1 hy2, e]


/-! ## 4. くり返しに落ち着くこと -/

/-- 十分先の段では、P 段ごとにくり返す。 -/
def Ev (f : Nat → Bool) (P : Nat) : Prop := ∃ T, ∀ t, T ≤ t → f (t + P) = f t

/-- 十分先の段では、ずっと同じ色。 -/
def Still (f : Nat → Bool) : Prop := ∃ T, ∀ t, T ≤ t → f (t + 1) = f t

theorem max_upto (Q : Nat → Nat → Prop) (mono : ∀ i a b, a ≤ b → Q i a → Q i b) :
    ∀ n, (∀ i, i < n → ∃ T, Q i T) → ∃ T, ∀ i, i < n → Q i T
  | 0, _ => ⟨0, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨T1, h1⟩ := max_upto Q mono n (fun i hi => h i (by omega))
    obtain ⟨T2, h2⟩ := h n (by omega)
    refine ⟨T1 + T2, fun i hi => ?_⟩
    by_cases e : i = n
    · subst e; exact mono _ _ _ (by omega) h2
    · exact mono _ _ _ (by omega) (h1 i (by omega))

/-- P 段おきに拾った P 本の列が、どれも同じ色に落ち着けば、もとの列は P 段ごとのくり返しに落ち着く。 -/
theorem ev_of_still {f : Nat → Bool} {P : Nat} (hP : 0 < P)
    (h : ∀ i, i < P → Still (fun t => f (P * t + i))) : Ev f P := by
  obtain ⟨T, hT⟩ := max_upto (fun i T => ∀ t, T ≤ t → f (P * (t + 1) + i) = f (P * t + i))
    (fun i a b hab ha t ht => ha t (Nat.le_trans hab ht)) P h
  refine ⟨P * T, fun s hs => ?_⟩
  have h1 : P * (s / P) + s % P = s := Nat.div_add_mod s P
  have h2 : T ≤ s / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [Nat.mul_comm]; exact hs)
  have h3 := hT (s % P) (Nat.mod_lt _ hP) (s / P) h2
  rw [Nat.mul_succ, show P * (s / P) + P + s % P = s + P by omega, h1] at h3
  exact h3

theorem still_of_ev {f : Nat → Bool} {P : Nat} (hP : 0 < P) (h : Ev f P) (i : Nat) :
    Still (fun t => f (P * t + i)) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  have h1 : t ≤ P * t := Nat.le_mul_of_pos_left t hP
  show f (P * (t + 1) + i) = f (P * t + i)
  rw [Nat.mul_succ, show P * t + P + i = (P * t + i) + P by omega]
  exact hT _ (by omega)

/-- 番号 w が B 以下の有限個なので、それぞれの性質を持つ n を、まとめて H 以内から選べる。 -/
theorem near_upto (Q : Nat → Int → Prop) :
    ∀ B, ∃ H : Nat, ∀ w, w < B → (∃ n, Q w n) → ∃ n : Int, n.natAbs ≤ H ∧ Q w n
  | 0 => ⟨0, fun w h => absurd h (Nat.not_lt_zero _)⟩
  | B + 1 => by
    obtain ⟨H, hH⟩ := near_upto Q B
    by_cases hB : ∃ n, Q B n
    · obtain ⟨n, hn⟩ := hB
      refine ⟨H + n.natAbs, fun w hw hq => ?_⟩
      by_cases e : w = B
      · subst e; exact ⟨n, by omega, hn⟩
      · obtain ⟨n', h1, h2⟩ := hH w (by omega) hq
        exact ⟨n', by omega, h2⟩
    · refine ⟨H, fun w hw hq => ?_⟩
      by_cases e : w = B
      · subst e; exact absurd hq hB
      · exact hH w (by omega) hq

/-! ## 5. 型があれば、くり返しの長い列は、必ず手前にある -/

theorem alg (P n t j c i s : Int) :
    P * (n + (s - c) * t) + j + c * (P * t + i) = s * (P * t + i) + (P * n + j - (s - c) * i) := by
  have e1 : P * (n + (s - c) * t) = P * n + (s * (P * t) - c * (P * t)) := by
    rw [Int.mul_add, Int.mul_left_comm, Int.sub_mul]
  have e2 : c * (P * t + i) = c * (P * t) + c * i := Int.mul_add _ _ _
  have e3 : s * (P * t + i) = s * (P * t) + s * i := Int.mul_add _ _ _
  have e4 : (s - c) * i = s * i - c * i := Int.sub_mul _ _ _
  omega

/-- 結果 2。縮める見方の型があって、傾き s の列の中に、p^k 段ごとのくり返しに落ち着かないものがあれば、
    そういう列が C·p^k 列目までにある。C は k によらない。 -/
theorem column_linear {F : Nat → Int → Bool} {p : Nat} {c : Int} (hp : 2 ≤ p) (Z : ZoomType F p p c) (s : Int) :
    ∃ C : Nat, ∀ (k : Nat) (j : Int), ¬ Ev (fun t => F t (s * t + j)) (p ^ k) →
      ∃ j' : Int, j'.natAbs ≤ C * p ^ k ∧ ¬ Ev (fun t => F t (s * t + j')) (p ^ k) := by
  obtain ⟨A, hZ⟩ := Z
  let g : Nat → Nat → Nat → Int → Nat → Bool := fun k i j0 n t =>
    F (p ^ k * t + i) ((p ^ k : Nat) * (n + (s - c) * t) + j0 + c * ((p ^ k * t + i : Nat) : Int))
  let Q : Nat → Int → Prop := fun w n => ∃ k i j0, i < p ^ k ∧ j0 < p ^ k ∧ walk p p A k 0 i j0 = w ∧
    ¬ Still (g k i j0 n)
  obtain ⟨H, hH⟩ := near_upto Q (bound A + 1)
  refine ⟨H + 1 + (s - c).natAbs, fun k j hj => ?_⟩
  have hP : 0 < p ^ k := pow_pos' hp k
  -- 段を p^k で割った余り i をひとつ選ぶ
  have hi : ∃ i, i < p ^ k ∧ ¬ Still (fun t => F (p ^ k * t + i) (s * ((p ^ k * t + i : Nat) : Int) + j)) := by
    apply Classical.byContradiction
    intro hne
    exact hj (ev_of_still hP (fun i hi => Classical.byContradiction (fun h => hne ⟨i, hi, h⟩)))
  obtain ⟨i, hi, hns⟩ := hi
  -- 列の番号を p^k で割る
  let a : Int := j + (s - c) * i
  have hP' : (0 : Int) < ((p ^ k : Nat) : Int) := by omega
  have hm0 : 0 ≤ a % ((p ^ k : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have hm1 : a % ((p ^ k : Nat) : Int) < ((p ^ k : Nat) : Int) := Int.emod_lt_of_pos _ hP'
  have hdm : ((p ^ k : Nat) : Int) * (a / ((p ^ k : Nat) : Int)) + a % ((p ^ k : Nat) : Int) = a := Int.ediv_add_emod a _
  let n : Int := a / ((p ^ k : Nat) : Int)
  let j0 : Nat := (a % ((p ^ k : Nat) : Int)).toNat
  have hj0 : (j0 : Int) = a % ((p ^ k : Nat) : Int) := Int.toNat_of_nonneg hm0
  have hj0' : j0 < p ^ k := by omega
  have push : ∀ t : Nat, ((p ^ k * t + i : Nat) : Int) = ((p ^ k : Nat) : Int) * t + i := fun t => by
    rw [Int.natCast_add, Int.natCast_mul]
  have e1 : ∀ n' : Int, g k i j0 n' = fun t : Nat =>
      F (p ^ k * t + i) (s * ((p ^ k * t + i : Nat) : Int) + (((p ^ k : Nat) : Int) * n' + j0 - (s - c) * i)) := by
    intro n'
    funext t
    show F _ _ = F _ _
    rw [push, alg]
  have hq : Q (walk p p A k 0 i j0) n := by
    refine ⟨k, i, j0, hi, hj0', rfl, ?_⟩
    rw [e1]
    have : ((p ^ k : Nat) : Int) * n + j0 - (s - c) * i = j := by
      show ((p ^ k : Nat) : Int) * (a / ((p ^ k : Nat) : Int)) + j0 - (s - c) * i = j
      rw [hj0, hdm]
      show j + (s - c) * i - (s - c) * i = j
      omega
    rw [this]
    exact hns
  obtain ⟨n', hn', k', i', j0', hi', hj'', e, hns'⟩ :=
    hH _ (Nat.lt_succ_of_le (walk_le p p A k 0 i j0 (Nat.zero_le _))) ⟨n, hq⟩
  have same : g k i j0 n' = g k' i' j0' n' := by
    funext t
    exact same_shape hp hp hZ hi hj0' hi' hj'' e.symm t (n' + (s - c) * t)
  rw [← same, e1] at hns'
  refine ⟨((p ^ k : Nat) : Int) * n' + j0 - (s - c) * i, ?_, fun hE => hns' (still_of_ev hP hE i)⟩
  have b1 : (((p ^ k : Nat) : Int) * n').natAbs ≤ H * p ^ k := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ hn'
  have b2 : ((s - c) * i).natAbs ≤ (s - c).natAbs * p ^ k := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt hi)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-! ## 6. 規則 30 の左の列 -/

theorem cell_far (R t : Nat) (x : Int) (h : t < x.natAbs) : cell R t x = bg R t := by
  induction t generalizing x with
  | zero => simp only [cell, bg, decide_eq_false_iff_not]; omega
  | succ t ih => simp only [cell, bg, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

/-- 左右を入れ替えた規則は、左右を入れ替えた模様になる。 -/
theorem mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) (x : Int) :
    cell R' t x = cell R t (-x) := by
  induction t generalizing x with
  | zero => exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    simp only [cell, h, ih]
    rw [show -(x - 1) = -x + 1 by omega, show -(x + 1) = -x - 1 by omega]

/-- 規則 135 の模様は、規則 30 の白黒を反転して、1 段と 1 マスずらしたもの。 -/
theorem negative (t : Nat) (x : Int) : cell 135 (t + 1) x = !cell 30 t (x - 1) := by
  induction t generalizing x with
  | zero =>
    have near : x = -1 ∨ x = 0 ∨ x = 1 ∨ (x < -1 ∨ 1 < x) := by omega
    rcases near with rfl | rfl | rfl | far
    · decide
    · decide
    · decide
    · have e : ∀ y : Int, y ≠ 0 → cell 135 0 y = false := fun _ hy => decide_eq_false hy
      show rule 135 (cell 135 0 (x - 1)) (cell 135 0 x) (cell 135 0 (x + 1)) = !decide (x - 1 = 0)
      rw [e _ (by omega), e _ (by omega), e _ (by omega), decide_eq_false (show ¬ (x - 1 = 0) by omega)]
      decide
  | succ t ih =>
    show rule 135 (cell 135 (t + 1) (x - 1)) (cell 135 (t + 1) x) (cell 135 (t + 1) (x + 1)) =
      !rule 30 (cell 30 t (x - 1 - 1)) (cell 30 t (x - 1)) (cell 30 t (x - 1 + 1))
    rw [ih, ih, ih, show x + 1 - 1 = x - 1 + 1 by omega]
    cases cell 30 t (x - 1 - 1) <;> cases cell 30 t (x - 1) <;> cases cell 30 t (x - 1 + 1) <;> decide

theorem bg30 (t : Nat) : bg 30 t = false := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bg, ih]; decide

theorem bg135 (t : Nat) : bg 135 (t + 1) = true := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bg] at ih ⊢; rw [ih]; decide

theorem edge30 (t : Nat) : cell 30 t (-(t : Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 30 (cell 30 t (-((t + 1 : Nat) : Int) - 1)) (cell 30 t (-((t + 1 : Nat) : Int)))
      (cell 30 t (-((t + 1 : Nat) : Int) + 1)) = true
    rw [cell_far 30 t _ (by omega), cell_far 30 t _ (by omega), bg30,
      show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, ih]
    decide


/-- 規則 30 の、左端から j 列目。左端のマスは、段 t では -t にある。 -/
def leftI (j : Int) (t : Nat) : Bool := cell 30 t (-(t : Int) + j)

def left (j t : Nat) : Bool := leftI j t

theorem leftI_neg (j : Int) (hj : j < 0) (t : Nat) : leftI j t = false := by
  simp only [leftI]; rw [cell_far 30 t _ (by omega), bg30]

theorem leftI_zero (t : Nat) : leftI 0 t = true := by
  simp only [leftI, Int.add_zero]; exact edge30 t

/-- 右どなりの 2 列から、左の列が決まる。 -/
theorem leftI_back (j : Int) (t : Nat) :
    leftI j t = xor (leftI (j + 2) (t + 1)) (leftI (j + 1) t || leftI (j + 2) t) := by
  have h : leftI (j + 2) (t + 1) = rule 30 (leftI j t) (leftI (j + 1) t) (leftI (j + 2) t) := by
    simp only [leftI]
    show rule 30 (cell 30 t (-((t + 1 : Nat) : Int) + (j + 2) - 1)) (cell 30 t (-((t + 1 : Nat) : Int) + (j + 2)))
      (cell 30 t (-((t + 1 : Nat) : Int) + (j + 2) + 1)) = _
    rw [show -((t + 1 : Nat) : Int) + (j + 2) - 1 = -(t : Int) + j by omega,
      show -((t + 1 : Nat) : Int) + (j + 2) = -(t : Int) + (j + 1) by omega,
      show -(t : Int) + (j + 1) + 1 = -(t : Int) + (j + 2) by omega]
  rw [h]
  cases leftI j t <;> cases leftI (j + 1) t <;> cases leftI (j + 2) t <;> decide

/-- 白黒の並びを番号にする。 -/
def enc (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * enc f n + (f n).toNat

theorem enc_lt (f : Nat → Bool) : ∀ n, enc f n < 2 ^ n
  | 0 => Nat.zero_lt_one
  | n + 1 => by
    have := enc_lt f n
    have : (f n).toNat ≤ 1 := Bool.toNat_le _
    simp only [enc, Nat.pow_succ]; omega

theorem enc_inj (f g : Nat → Bool) : ∀ n, enc f n = enc g n → ∀ i, i < n → f i = g i
  | 0, _, i, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, i, hi => by
    simp only [enc] at e
    have h1 : (f n).toNat ≤ 1 := Bool.toNat_le _
    have h2 : (g n).toNat ≤ 1 := Bool.toNat_le _
    by_cases hn : i = n
    · subst hn
      have : (f i).toNat = (g i).toNat := by omega
      revert this
      cases f i <;> cases g i <;> decide
    · exact enc_inj f g n (by omega) i (by omega)

theorem per_mul (f : Nat → Bool) (T P : Nat) (h : ∀ t, T ≤ t → f (t + P) = f t) :
    ∀ m t, T ≤ t → f (t + P * m) = f t
  | 0, t, _ => by rw [Nat.mul_zero, Nat.add_zero]
  | m + 1, t, ht => by rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), per_mul f T P h m t ht]

/-- くり返しに落ち着いた 2 本の列は、P 段ぶん同じなら、その先もずっと同じ。 -/
theorem same_after (f g : Nat → Bool) (T P : Nat) (hP : 0 < P) (hf : ∀ t, T ≤ t → f (t + P) = f t)
    (hg : ∀ t, T ≤ t → g (t + P) = g t) (h : ∀ i, i < P → f (T + i) = g (T + i)) (t : Nat) (ht : T ≤ t) : f t = g t := by
  have h1 : P * ((t - T) / P) + (t - T) % P = t - T := Nat.div_add_mod _ _
  have e : t = (T + (t - T) % P) + P * ((t - T) / P) := by omega
  rw [e, per_mul f T P hf _ _ (by omega), per_mul g T P hg _ _ (by omega)]
  exact h _ (Nat.mod_lt _ hP)

/-- 結果 1。どんな段数 P を選んでも、P 段ごとのくり返しに落ち着かない左の列がある。 -/
theorem left_never (P : Nat) (hP : 0 < P) : ∃ j : Nat, ¬ Ev (left j) P := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ j : Nat, Ev (left j) P := fun j => Classical.byContradiction (fun h => hne ⟨j, h⟩)
  -- 2^(2P) + 2 本の列が、全部落ち着いた段 T
  obtain ⟨T, hT⟩ := max_upto (fun j T => ∀ t, T ≤ t → left j (t + P) = left j t)
    (fun i a b hab ha t ht => ha t (Nat.le_trans hab ht)) (2 ^ (2 * P) + 2) (fun j _ => hall j)
  -- となりあう 2 列の、P 段ぶんの並びを番号にする
  let w : Nat → Nat → Bool := fun j i => if i < P then left j (T + i) else left (j + 1) (T + (i - P))
  obtain ⟨a, b, hab, hb, e⟩ := pigeon (2 ^ (2 * P)) (fun j => enc (w j) (2 * P)) (fun j _ => enc_lt _ _)
  have hw := enc_inj (w a) (w b) (2 * P) e
  have h0 : ∀ t, T ≤ t → left a t = left b t :=
    same_after _ _ T P hP (hT a (by omega)) (hT b (by omega)) (fun i hi => by
      have := hw i (by omega)
      simp only [w, if_pos hi] at this; exact this)
  have h1 : ∀ t, T ≤ t → left (a + 1) t = left (b + 1) t :=
    same_after _ _ T P hP (hT _ (by omega)) (hT _ (by omega)) (fun i hi => by
      have := hw (P + i) (by omega)
      simp only [w, if_neg (show ¬ P + i < P by omega), show P + i - P = i by omega] at this; exact this)
  -- 左へ 1 列ずつ戻っても同じ
  have back : ∀ m : Nat, ∀ t, T ≤ t → leftI ((a : Int) - m) t = leftI ((b : Int) - m) t ∧
      leftI ((a : Int) - m + 1) t = leftI ((b : Int) - m + 1) t := by
    intro m
    induction m with
    | zero =>
      intro t ht
      refine ⟨?_, ?_⟩
      · have := h0 t ht; simp only [left] at this
        rw [show (a : Int) - (0 : Nat) = a by omega, show (b : Int) - (0 : Nat) = b by omega]; exact this
      · have := h1 t ht; simp only [left] at this
        rw [show (a : Int) - (0 : Nat) + 1 = ((a + 1 : Nat) : Int) by omega,
          show (b : Int) - (0 : Nat) + 1 = ((b + 1 : Nat) : Int) by omega]; exact this
    | succ m ih =>
      intro t ht
      have i0 := ih t ht
      have i1 := ih (t + 1) (by omega)
      have ea : (a : Int) - (m + 1 : Nat) + 1 = (a : Int) - m := by omega
      have eb : (b : Int) - (m + 1 : Nat) + 1 = (b : Int) - m := by omega
      refine ⟨?_, by rw [ea, eb]; exact i0.1⟩
      rw [leftI_back, leftI_back ((b : Int) - (m + 1 : Nat)), ea, eb,
        show (a : Int) - (m + 1 : Nat) + 2 = (a : Int) - m + 1 by omega,
        show (b : Int) - (m + 1 : Nat) + 2 = (b : Int) - m + 1 by omega, i0.1, i0.2, i1.2]
  -- 左端より外は白。だから、列 b - a - 1 と、その左どなりも白
  have z1 : ∀ t, T ≤ t → leftI ((b : Int) - a - 1) t = false := fun t ht => by
    have := (back (a + 1) t ht).1
    rw [show (a : Int) - (a + 1 : Nat) = -1 by omega, show (b : Int) - (a + 1 : Nat) = (b : Int) - a - 1 by omega,
      leftI_neg _ (by decide)] at this
    exact this.symm
  have z2 : ∀ t, T ≤ t → leftI ((b : Int) - a - 2) t = false := fun t ht => by
    have := (back (a + 2) t ht).1
    rw [show (a : Int) - (a + 2 : Nat) = -2 by omega, show (b : Int) - (a + 2 : Nat) = (b : Int) - a - 2 by omega,
      leftI_neg _ (by decide)] at this
    exact this.symm
  -- 白い 2 列の左は、ずっと白。左端が黒いことと食い違う
  have white : ∀ m : Nat, ∀ t, T ≤ t → leftI ((b : Int) - a - 2 - m) t = false ∧ leftI ((b : Int) - a - 2 - m + 1) t = false := by
    intro m
    induction m with
    | zero =>
      intro t ht
      refine ⟨by rw [show (b : Int) - a - 2 - (0 : Nat) = (b : Int) - a - 2 by omega]; exact z2 t ht,
        by rw [show (b : Int) - a - 2 - (0 : Nat) + 1 = (b : Int) - a - 1 by omega]; exact z1 t ht⟩
    | succ m ih =>
      intro t ht
      have i0 := ih t ht
      have i1 := ih (t + 1) (by omega)
      have e1 : (b : Int) - a - 2 - (m + 1 : Nat) + 1 = (b : Int) - a - 2 - m := by omega
      have e2 : (b : Int) - a - 2 - (m + 1 : Nat) + 2 = (b : Int) - a - 2 - m + 1 := by omega
      refine ⟨?_, by rw [e1]; exact i0.1⟩
      rw [leftI_back, e1, e2, i0.1, i0.2, i1.2]; rfl
  have last := (white (b - a - 1) T (Nat.le_refl T)).2
  rw [show (b : Int) - a - 2 - (b - a - 1 : Nat) + 1 = 0 by omega, leftI_zero] at last
  exact absurd last (by decide)

/-! ## 7. まとめ -/

theorem ev_leftI {j : Int} {P : Nat} (h : ¬ Ev (leftI j) P) : 0 ≤ j := by
  apply Classical.byContradiction
  intro hj
  exact h ⟨0, fun t _ => by rw [leftI_neg j (by omega), leftI_neg j (by omega)]⟩

theorem ev_not {f g : Nat → Bool} (h : ∀ t, g (t + 1) = !f t) (P : Nat) : Ev f P ↔ Ev g P := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T + 1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [show u + 1 + P = (u + P) + 1 by omega, h, h, hT u (by omega)]
  · rintro ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have := hT (t + 1) (by omega)
    rw [show t + 1 + P = (t + P) + 1 by omega, h, h] at this
    exact Bool.not_inj this

/-- 規則 30 の仲間 4 つの模様は、どれも規則 30 の左の列を持っている。 -/
theorem family {R : Nat} (hR : R ∈ [30, 86, 135, 149]) : ∃ (s σ : Int) (d : Int), (σ = 1 ∨ σ = -1) ∧ (d = 0 ∨ d = 2) ∧
    ∀ (j : Int) (P : Nat), Ev (fun t : Nat => cell R t (s * t + j)) P ↔ Ev (leftI (σ * j - d)) P := by
  have m86 : ∀ t x, cell 86 t x = cell 30 t (-x) := mirror (by decide)
  have m149 : ∀ t x, cell 149 t x = cell 135 t (-x) := mirror (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · refine ⟨-1, 1, 0, Or.inl rfl, Or.inl rfl, fun j P => ?_⟩
    have : (fun t : Nat => cell 30 t (-1 * t + j)) = leftI (1 * j - 0) := by
      funext t; simp only [leftI]; congr 1; omega
    rw [this]
  · refine ⟨1, -1, 0, Or.inr rfl, Or.inl rfl, fun j P => ?_⟩
    have : (fun t : Nat => cell 86 t (1 * t + j)) = leftI (-1 * j - 0) := by
      funext t; simp only [leftI]; rw [m86]; congr 1; omega
    rw [this]
  · refine ⟨-1, 1, 2, Or.inl rfl, Or.inr rfl, fun j P => ?_⟩
    refine (ev_not (fun t => ?_) P).symm
    show cell 135 (t + 1) (-1 * ((t + 1 : Nat) : Int) + j) = _
    simp only [leftI]; rw [negative]; congr 2; omega
  · refine ⟨1, -1, 2, Or.inr rfl, Or.inr rfl, fun j P => ?_⟩
    refine (ev_not (fun t => ?_) P).symm
    show cell 149 (t + 1) (1 * ((t + 1 : Nat) : Int) + j) = _
    simp only [leftI]; rw [m149, negative]; congr 2; omega

/-- 結果 3。規則 30 の仲間 4 つのどれかに、縦と横を同じ割合で縮める見方の型があるとする。
    すると、規則 30 の左端から C·p^k 列目までに、p^k 段ごとのくり返しに落ち着かない列がある。C は k によらない。 -/
theorem left_linear (R : Nat) (hR : R ∈ [30, 86, 135, 149]) (p : Nat) (hp : 2 ≤ p) (c : Int) (Z : ZoomType (cell R) p p c) :
    ∃ C : Nat, ∀ k : Nat, ∃ j : Nat, j ≤ C * p ^ k ∧ ¬ Ev (left j) (p ^ k) := by
  obtain ⟨s, σ, d, hσ, hd, hfam⟩ := family hR
  obtain ⟨C, hC⟩ := column_linear hp Z s
  refine ⟨C, fun k => ?_⟩
  obtain ⟨j, hj⟩ := left_never (p ^ k) (pow_pos' hp k)
  have h1 : ¬ Ev (fun t : Nat => cell R t (s * t + σ * ((j : Int) + d))) (p ^ k) := by
    rw [hfam, show σ * (σ * ((j : Int) + d)) - d = j by rcases hσ with rfl | rfl <;> omega]
    exact hj
  obtain ⟨j', hb, h2⟩ := hC k _ h1
  rw [hfam] at h2
  have h3 := ev_leftI h2
  refine ⟨(σ * j' - d).toNat, ?_, ?_⟩
  · have : (σ * j').natAbs = j'.natAbs := by rcases hσ with rfl | rfl <;> omega
    rcases hd with rfl | rfl <;> omega
  · have e : left (σ * j' - d).toNat = leftI (σ * j' - d) := by
      funext t; simp only [left]; rw [Int.toNat_of_nonneg h3]
    rw [e]; exact h2

/-- 結果 4。左の列のくり返しの伸び方が、列の番号に比べて遅すぎる(何倍の余裕 C を見ても、どこかの k で、
    C·p^k 列目までが全部 p^k 段ごとのくり返しに落ち着く)と分かれば、型はない。 -/
theorem slow_left_no_zoom (R : Nat) (hR : R ∈ [30, 86, 135, 149]) (p : Nat) (hp : 2 ≤ p) (c : Int)
    (slow : ∀ C : Nat, ∃ k : Nat, ∀ j : Nat, j ≤ C * p ^ k → Ev (left j) (p ^ k)) : ¬ ZoomType (cell R) p p c := by
  intro Z
  obtain ⟨C, hC⟩ := left_linear R hR p hp c Z
  obtain ⟨k, hk⟩ := slow C
  obtain ⟨j, h1, h2⟩ := hC k
  exact h2 (hk j h1)

#print axioms left_never
#print axioms column_linear
#print axioms left_linear
#print axioms slow_left_no_zoom

end Left
