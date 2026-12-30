/-
  v0.9 で型が見つからなかった残りの 9 規則。縮める見方の型と、規則 73 の外側

  ■ 証明していること(黒 1 マスから始めた模様について)
  1. 縦と横を違う割合で縮める見方には、9 規則とも型がない(5 節)
       no_zoom_unequal      30 86 135 149 45 101 75 89 73。p 段ごと・q マスごと(p ≠ q)で、枠の動かし方 c は何でもよい
  2. 8 規則は、3 段ごと・3 マスごとに縮める見方にも型がない(8 節)
       no_zoom_three        30 86 135 149 45 101 75 89。枠の動かし方は 3 通り(止める、右へ、左へ)
  3. 8 規則で、縦と横を同じ割合で縮める見方(2 段ごと・2 マスごとなど)に型があるとすると(8 節)
       zoom_linear          端から z 列目の斜めの列は、どれも C·(z+1) 段以内のくり返しになる
       superlinear_no_zoom  だから、くり返しの段数が z の何倍よりも速く伸びると分かれば、型はない。
                            その性質(Superlinear)は証明していない
       periods_at_least     分かっている側。右端から 4Q 列目までのどこかに、2Q 段ごとにはくり返さない列がある
  4. 規則 73 の外側(9 節)
       outer73              右端から z 列目(z ≥ 2)は、7z ≤ 3t となる段 t では、決まった模様 w73 になる
       outer73_left         左端からも同じ
       stationary73         真ん中から 4t/7 マスより外側では、端の 5 マスを除いて、どのマスも 3 段前と同じ色
       copies73             だから、両端とも写しの型になる

  ■ 確かめ方
       lean last_9.lean
     Lean 4.13.0。外部パッケージなし。20 秒ほど。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1 節の定義と、上に挙げた定理の文。Superlinear(8 節)と CopiesRight、CopiesLeft(9 節)は、定理の文に出てくる定義。

  ■ 出典
     rule、cell、bg は v0.9 の oeis_empirical_15.lean と同じ文。
     表の読み方 read は、remaining_28.lean の read を、横を q 進数で読むように広げたもの。q = 2 なら同じで、
     remaining_28.lean の nested_color は、ここの ZoomType の式そのものになる。
     6 節は no_walk_8.lean の 2〜5 節と同じ。CopiesRight と CopiesLeft は no_walk_8.lean と同じ文。
-/

namespace Last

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

/-- どの段の並べ方を選んでも、形の番号が同じになる 2 つの段がある。 -/
theorem collide {F : Nat → Int → Bool} {p q : Nat} {c : Int} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (Z : ZoomType F p q c) (k0 : Nat) (i j : Nat → Nat) (hi : ∀ k, k0 ≤ k → i k < p ^ k) (hj : ∀ k, k0 ≤ k → j k < q ^ k) :
    ∃ k k', k0 ≤ k ∧ k < k' ∧ ∀ (t : Nat) (y : Int),
      F (p ^ k * t + i k) ((q ^ k : Nat) * y + j k + c * ((p ^ k * t + i k : Nat) : Int)) =
      F (p ^ k' * t + i k') ((q ^ k' : Nat) * y + j k' + c * ((p ^ k' * t + i k' : Nat) : Int)) := by
  obtain ⟨A, hZ⟩ := Z
  obtain ⟨a, b, hab, _, e⟩ := pigeon (bound A + 1) (fun a => walk p q A (k0 + a) 0 (i (k0 + a)) (j (k0 + a)))
    (fun a _ => Nat.lt_succ_of_le (walk_le p q A _ 0 _ _ (Nat.zero_le _)))
  exact ⟨k0 + a, k0 + b, by omega, by omega,
    same_shape hp hq hZ (hi _ (by omega)) (hj _ (by omega)) (hi _ (by omega)) (hj _ (by omega)) e⟩

/-! ## 4. 縮める見方の型がないこと(1)　横と縦の縮め方が違う見方

模様の端が、段ごとに決まった速さで動いていて、端の外側が背景の色、端のマスが背景と違う色なら、
縦と横を違う割合で縮める見方には型がない。縮めるたびに、端の傾きが変わってしまうから。 -/

theorem pow_lt_pow_base {p q : Nat} (h : p < q) : ∀ d : Nat, 1 ≤ d → p ^ d < q ^ d
  | 0, h0 => absurd h0 (by decide)
  | 1, _ => by simp only [Nat.pow_one]; exact h
  | d + 2, _ => by
    have ih := pow_lt_pow_base h (d + 1) (by omega)
    rw [Nat.pow_succ p (d + 1), Nat.pow_succ q (d + 1)]
    exact Nat.mul_lt_mul_of_lt_of_le ih (Nat.le_of_lt h) (by omega)

theorem alg_on (u c o P Q j : Int) :
    Q * ((u - 2 * c) * P + o) + j + c * (2 * (P * Q)) = u * (P * Q) + (Q * o + j) := by
  have h1 : Q * ((u - 2 * c) * P) = u * (P * Q) - 2 * (c * (P * Q)) := by
    rw [Int.mul_comm Q, Int.mul_assoc, Int.sub_mul, Int.mul_assoc]
  have h2 : c * (2 * (P * Q)) = 2 * (c * (P * Q)) := Int.mul_left_comm c 2 (P * Q)
  rw [Int.mul_add, h1, h2]
  omega

theorem alg_off (u c o P Q P' Q' j : Int) :
    Q * ((u - 2 * c) * P' + o) + j + c * (2 * (P * Q')) - (u * (P * Q') + (Q * o + j)) =
      (u - 2 * c) * (Q * P' - P * Q') := by
  have h1 : Q * ((u - 2 * c) * P') = u * (Q * P') - 2 * (c * (Q * P')) := by
    rw [Int.mul_comm Q, Int.mul_assoc, Int.sub_mul, Int.mul_assoc, Int.mul_comm P' Q]
  have h2 : c * (2 * (P * Q')) = 2 * (c * (P * Q')) := Int.mul_left_comm c 2 (P * Q')
  have h3 : (u - 2 * c) * (Q * P' - P * Q') =
      u * (Q * P') - u * (P * Q') - 2 * (c * (Q * P')) + 2 * (c * (P * Q')) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
    omega
  rw [Int.mul_add, h1, h2, h3]
  omega

theorem edge_lemma {F : Nat → Int → Bool} {p q : Nat} {c : Int} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q)
    (Z : ZoomType F p q c) (b0 : Bool) (u e o : Int) (j : Nat → Nat) (k0 : Nat)
    (hj : ∀ k, k0 ≤ k → e = (q ^ k : Nat) * o + j k ∧ j k < q ^ k)
    (side : Int) (hside : side = 1 ∨ side = -1) (hw : u - 2 * c ≠ 0)
    (hon : ∀ n : Nat, 1 ≤ n → F (2 * n) (u * n + e) ≠ b0)
    (hoff : ∀ n : Nat, 1 ≤ n → ∀ x : Int, 0 < side * (x - (u * n + e)) → F (2 * n) x = b0) : False := by
  obtain ⟨k, k', hk0, hkk', hE⟩ := collide hp hq Z k0 (fun _ => 0) j (fun k _ => pow_pos' hp k)
    (fun k hk => (hj k hk).2)
  -- 段 K での端の点。時刻 2 * p^K * q^K、位置 u * p^K * q^K + e。
  have on : ∀ K, k0 ≤ K → F (p ^ K * (2 * q ^ K) + 0)
      ((q ^ K : Nat) * ((u - 2 * c) * (p ^ K : Nat) + o) + j K + c * ((p ^ K * (2 * q ^ K) + 0 : Nat) : Int)) ≠ b0 := by
    intro K hK
    have hn : 1 ≤ p ^ K * q ^ K := Nat.mul_pos (pow_pos' hp K) (pow_pos' hq K)
    have et : p ^ K * (2 * q ^ K) + 0 = 2 * (p ^ K * q ^ K) := by rw [Nat.add_zero, Nat.mul_left_comm]
    have ex : ((q ^ K : Nat) : Int) * ((u - 2 * c) * (p ^ K : Nat) + o) + j K +
        c * ((p ^ K * (2 * q ^ K) + 0 : Nat) : Int) = u * ((p ^ K * q ^ K : Nat) : Int) + e := by
      rw [et, Int.natCast_mul, Int.natCast_mul, (hj K hK).1, ← alg_on]
      rfl
    rw [ex, et]
    exact hon _ hn
  -- 段 K の模様を、段 K' の端の点で見る。
  have off : ∀ K K', k0 ≤ K → k0 ≤ K' →
      0 < side * ((u - 2 * c) * ((q ^ K * p ^ K' : Nat) - (p ^ K * q ^ K' : Nat) : Int)) →
      F (p ^ K * (2 * q ^ K') + 0)
        ((q ^ K : Nat) * ((u - 2 * c) * (p ^ K' : Nat) + o) + j K + c * ((p ^ K * (2 * q ^ K') + 0 : Nat) : Int)) = b0 := by
    intro K K' hK _ hpos
    have hn : 1 ≤ p ^ K * q ^ K' := Nat.mul_pos (pow_pos' hp K) (pow_pos' hq K')
    have et : p ^ K * (2 * q ^ K') + 0 = 2 * (p ^ K * q ^ K') := by rw [Nat.add_zero, Nat.mul_left_comm]
    have two : ((2 * (p ^ K * q ^ K') : Nat) : Int) = 2 * ((p ^ K * q ^ K' : Nat) : Int) := by omega
    rw [et]
    apply hoff _ hn
    rw [two, (hj K hK).1]
    have := alg_off u c o (p ^ K : Nat) (q ^ K : Nat) (p ^ K' : Nat) (q ^ K' : Nat) (j K)
    simp only [Int.natCast_mul] at hpos ⊢
    rw [this]
    exact hpos
  -- 2 つの段の端の傾きは違う。
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have eA : q ^ k * p ^ (k + d) = (p ^ k * q ^ k) * p ^ d := by
    rw [Nat.pow_add, Nat.mul_left_comm, ← Nat.mul_assoc]
  have eB : p ^ k * q ^ (k + d) = (p ^ k * q ^ k) * q ^ d := by
    rw [Nat.pow_add, ← Nat.mul_assoc]
  have hM : 0 < p ^ k * q ^ k := Nat.mul_pos (pow_pos' hp k) (pow_pos' hq k)
  have hAB : q ^ k * p ^ (k + d) ≠ p ^ k * q ^ (k + d) := by
    rw [eA, eB]
    intro h
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
    · exact absurd h (Nat.ne_of_lt ((Nat.mul_lt_mul_left hM).mpr (pow_lt_pow_base hlt d hd1)))
    · exact absurd h (Nat.ne_of_gt ((Nat.mul_lt_mul_left hM).mpr (pow_lt_pow_base hgt d hd1)))
  -- どちらかの段で、端の点がもう一方の段では外側になる。
  generalize hA : q ^ k * p ^ (k + d) = A at hAB
  generalize hB : p ^ k * q ^ (k + d) = B at hAB
  have hX : (u - 2 * c) * ((A : Int) - (B : Int)) ≠ 0 := Int.mul_ne_zero hw (by omega)
  have hY : (u - 2 * c) * ((B : Int) - (A : Int)) = -((u - 2 * c) * ((A : Int) - (B : Int))) := by
    rw [show (B : Int) - (A : Int) = -((A : Int) - (B : Int)) by omega, Int.mul_neg]
  have case1 : 0 < side * ((u - 2 * c) * ((A : Int) - (B : Int))) → False := by
    intro h
    have h1 := off k (k + d) hk0 (by omega) (by rw [hA, hB]; exact h)
    rw [hE] at h1
    exact on (k + d) (by omega) h1
  have case2 : 0 < side * ((u - 2 * c) * ((B : Int) - (A : Int))) → False := by
    intro h
    have hA' : q ^ (k + d) * p ^ k = B := by rw [← hB, Nat.mul_comm]
    have hB' : p ^ (k + d) * q ^ k = A := by rw [← hA, Nat.mul_comm]
    have h1 := off (k + d) k (by omega) hk0 (by rw [hA', hB']; exact h)
    rw [← hE] at h1
    exact on k hk0 h1
  rw [hY] at case2
  generalize (u - 2 * c) * ((A : Int) - (B : Int)) = X at hX case1 case2
  rcases hside with rfl | rfl
  · by_cases hx : 0 < X
    · exact case1 (by omega)
    · exact case2 (by omega)
  · by_cases hx : 0 < X
    · exact case2 (by omega)
    · exact case1 (by omega)

/-! ## 5. 9 規則の模様の端 -/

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

theorem bg_mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) : bg R' t = bg R t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bg, h, ih]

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

theorem bg_alt (R : Nat) (h0 : rule R false false false = true) (h1 : rule R true true true = false) (k : Nat) :
    bg R (2 * k) = false ∧ bg R (2 * k + 1) = true := by
  induction k with
  | zero => exact ⟨rfl, by show rule R false false false = true; exact h0⟩
  | succ k ih =>
    have e : bg R (2 * (k + 1)) = false := by
      show rule R (bg R (2 * k + 1)) (bg R (2 * k + 1)) (bg R (2 * k + 1)) = false
      rw [ih.2]; exact h1
    refine ⟨e, ?_⟩
    show rule R (bg R (2 * (k + 1))) (bg R (2 * (k + 1))) (bg R (2 * (k + 1))) = true
    rw [e]; exact h0

/-- 右端のマスは、いつも背景と違う色。 -/
theorem right_edge (R : Nat) (h : ∀ b, rule R (!b) b b = !rule R b b b) : ∀ t : Nat, cell R t t = !bg R t
  | 0 => rfl
  | t + 1 => by
    show rule R (cell R t ((t + 1 : Nat) - 1)) (cell R t (t + 1 : Nat)) (cell R t ((t + 1 : Nat) + 1)) = _
    rw [show ((t + 1 : Nat) : Int) - 1 = t by omega, cell_far R t ((t + 1 : Nat) : Int) (by omega),
      cell_far R t (((t + 1 : Nat) : Int) + 1) (by omega), right_edge R h t, h]
    rfl

/-- 左端のマスは、いつも背景と違う色。 -/
theorem left_edge (R : Nat) (h : ∀ b, rule R b b (!b) = !rule R b b b) : ∀ t : Nat, cell R t (-t) = !bg R t
  | 0 => rfl
  | t + 1 => by
    show rule R (cell R t (-((t + 1 : Nat) : Int) - 1)) (cell R t (-((t + 1 : Nat) : Int)))
      (cell R t (-((t + 1 : Nat) : Int) + 1)) = _
    rw [show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, cell_far R t (-((t + 1 : Nat) : Int) - 1) (by omega),
      cell_far R t (-((t + 1 : Nat) : Int)) (by omega), left_edge R h t, h]
    rfl

theorem edge30 (t : Nat) : cell 30 t (-(t : Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 30 (cell 30 t (-((t + 1 : Nat) : Int) - 1)) (cell 30 t (-((t + 1 : Nat) : Int)))
      (cell 30 t (-((t + 1 : Nat) : Int) + 1)) = true
    rw [cell_far 30 t _ (by omega), cell_far 30 t _ (by omega), bg30,
      show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, ih]
    decide

/-- 規則 45 の左の境。偶数段 2n では、マス -n が黒で、その左は全部白。 -/
theorem left45 : ∀ n : Nat, cell 45 (2 * n) (-(n : Int)) = true ∧ ∀ x : Int, x < -(n : Int) → cell 45 (2 * n) x = false
  | 0 => ⟨rfl, fun x hx => decide_eq_false (by omega)⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := left45 n
    have c1 : ∀ x : Int, cell 45 (2 * n + 1) x = rule 45 (cell 45 (2 * n) (x - 1)) (cell 45 (2 * n) x) (cell 45 (2 * n) (x + 1)) :=
      fun _ => rfl
    have o1 : ∀ x : Int, x ≤ -(n : Int) - 2 → cell 45 (2 * n + 1) x = true := by
      intro x hx; rw [c1, h1 _ (by omega), h1 _ (by omega), h1 _ (by omega)]; rfl
    have o2 : cell 45 (2 * n + 1) (-(n : Int) - 1) = false := by
      rw [c1, h1 _ (by omega), h1 _ (by omega), show -(n : Int) - 1 + 1 = -(n : Int) by omega, h0]; rfl
    have o3 : cell 45 (2 * n + 1) (-(n : Int)) = true := by
      rw [c1, h1 _ (by omega), h0]; cases cell 45 (2 * n) (-(n : Int) + 1) <;> rfl
    have c2 : ∀ x : Int, cell 45 (2 * (n + 1)) x =
        rule 45 (cell 45 (2 * n + 1) (x - 1)) (cell 45 (2 * n + 1) x) (cell 45 (2 * n + 1) (x + 1)) := fun _ => rfl
    refine ⟨?_, fun x hx => ?_⟩
    · rw [c2, show -((n + 1 : Nat) : Int) - 1 = -(n : Int) - 2 by omega, o1 _ (Int.le_refl _),
        show -((n + 1 : Nat) : Int) = -(n : Int) - 1 by omega, o2,
        show -(n : Int) - 1 + 1 = -(n : Int) by omega, o3]; rfl
    · rw [c2]
      by_cases e : x = -(n : Int) - 2
      · subst e
        rw [o1 _ (by omega), o1 _ (Int.le_refl _), show -(n : Int) - 2 + 1 = -(n : Int) - 1 by omega, o2]; rfl
      · rw [o1 _ (by omega), o1 _ (by omega), o1 _ (by omega)]; rfl

/-- 規則 75 の左の境。偶数段 2n では、マス -n が黒、-n+1 が白で、その左は全部白。 -/
theorem left75 : ∀ n : Nat, cell 75 (2 * n) (-(n : Int)) = true ∧ cell 75 (2 * n) (-(n : Int) + 1) = false ∧
    ∀ x : Int, x < -(n : Int) → cell 75 (2 * n) x = false
  | 0 => ⟨rfl, rfl, fun x hx => decide_eq_false (by omega)⟩
  | n + 1 => by
    obtain ⟨h0, h2, h1⟩ := left75 n
    have c1 : ∀ x : Int, cell 75 (2 * n + 1) x = rule 75 (cell 75 (2 * n) (x - 1)) (cell 75 (2 * n) x) (cell 75 (2 * n) (x + 1)) :=
      fun _ => rfl
    have o1 : ∀ x : Int, x ≤ -(n : Int) - 2 → cell 75 (2 * n + 1) x = true := by
      intro x hx; rw [c1, h1 _ (by omega), h1 _ (by omega), h1 _ (by omega)]; rfl
    have o2 : cell 75 (2 * n + 1) (-(n : Int) - 1) = true := by
      rw [c1, h1 _ (by omega), h1 _ (by omega), show -(n : Int) - 1 + 1 = -(n : Int) by omega, h0]; rfl
    have o3 : cell 75 (2 * n + 1) (-(n : Int)) = false := by
      rw [c1, h1 _ (by omega), h0, h2]; rfl
    have c2 : ∀ x : Int, cell 75 (2 * (n + 1)) x =
        rule 75 (cell 75 (2 * n + 1) (x - 1)) (cell 75 (2 * n + 1) x) (cell 75 (2 * n + 1) (x + 1)) := fun _ => rfl
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · rw [c2, show -((n + 1 : Nat) : Int) - 1 = -(n : Int) - 2 by omega, o1 _ (Int.le_refl _),
        show -((n + 1 : Nat) : Int) = -(n : Int) - 1 by omega, o2,
        show -(n : Int) - 1 + 1 = -(n : Int) by omega, o3]; rfl
    · rw [c2, show -((n + 1 : Nat) : Int) + 1 - 1 = -(n : Int) - 1 by omega, o2,
        show -((n + 1 : Nat) : Int) + 1 = -(n : Int) by omega, o3]
      cases cell 75 (2 * n + 1) (-(n : Int) + 1) <;> rfl
    · rw [c2]
      by_cases e : x = -(n : Int) - 2
      · subst e
        rw [o1 _ (by omega), o1 _ (Int.le_refl _), show -(n : Int) - 2 + 1 = -(n : Int) - 1 by omega, o2]; rfl
      · rw [o1 _ (by omega), o1 _ (by omega), o1 _ (by omega)]; rfl

/-- 偶数段 2n での端。位置 u·n + e のマスは背景と違う色で、side の向きの外側は全部背景の色。 -/
def Edge (F : Nat → Int → Bool) (b0 : Bool) (u e side : Int) : Prop :=
  (∀ n : Nat, 1 ≤ n → F (2 * n) (u * n + e) ≠ b0) ∧
  (∀ n : Nat, 1 ≤ n → ∀ x : Int, 0 < side * (x - (u * n + e)) → F (2 * n) x = b0)

theorem no_zoom_edge {F : Nat → Int → Bool} {p q : Nat} {c : Int} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q)
    (Z : ZoomType F p q c) {b0 : Bool} {u e side : Int} (hside : side = 1 ∨ side = -1) (hw : u - 2 * c ≠ 0)
    (hE : Edge F b0 u e side) : False := by
  by_cases he : 0 ≤ e
  · apply edge_lemma hp hq hpq Z b0 u e 0 (fun _ => e.toNat) (e.toNat + 1) _ side hside hw hE.1 hE.2
    intro k hk
    have := lt_pow hq k
    dsimp only
    exact ⟨by omega, by omega⟩
  · apply edge_lemma hp hq hpq Z b0 u e (-1) (fun k => q ^ k - (-e).toNat) (-e).toNat _ side hside hw hE.1 hE.2
    intro k hk
    have := lt_pow hq k
    dsimp only
    constructor
    · omega
    · omega

theorem edge_mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) {b0 : Bool} {u e side : Int}
    (hE : Edge (cell R) b0 u e side) : Edge (cell R') b0 (-u) (-e) (-side) := by
  refine ⟨fun n hn => ?_, fun n hn x hx => ?_⟩
  · rw [mirror h, show -(-u * (n : Int) + -e) = u * n + e by rw [Int.neg_mul]; omega]
    exact hE.1 n hn
  · rw [mirror h]
    apply hE.2 n hn
    have : -side * (x - (-u * (n : Int) + -e)) = side * (-x - (u * n + e)) := by
      rw [Int.neg_mul, show x - (-u * (n : Int) + -e) = -(-x - (u * n + e)) by rw [Int.neg_mul]; omega, Int.mul_neg,
        Int.neg_neg]
    rw [← this]
    exact hx

theorem far_out {R : Nat} {b0 : Bool} (hb : ∀ n : Nat, 1 ≤ n → bg R (2 * n) = b0) (side u : Int)
    (hside : side = 1 ∨ side = -1) (hu : u = 2 * side) :
    ∀ n : Nat, 1 ≤ n → ∀ x : Int, 0 < side * (x - (u * n + 0)) → cell R (2 * n) x = b0 := by
  intro n hn x hx
  rw [cell_far R _ x (by rcases hside with rfl | rfl <;> subst hu <;> omega), hb n hn]

theorem bg_even_false {R : Nat} (h0 : rule R false false false = true) (h1 : rule R true true true = false) :
    ∀ n : Nat, 1 ≤ n → bg R (2 * n) = false := fun n _ => (bg_alt R h0 h1 n).1

theorem R30 : Edge (cell 30) false 2 0 1 :=
  ⟨fun n _ => by rw [show 2 * (n : Int) + 0 = ((2 * n : Nat) : Int) by omega, right_edge 30 (by decide), bg30]; decide,
   far_out (fun n _ => bg30 _) 1 2 (Or.inl rfl) rfl⟩

theorem L30 : Edge (cell 30) false (-2) 0 (-1) :=
  ⟨fun n _ => by rw [show -2 * (n : Int) + 0 = -((2 * n : Nat) : Int) by omega, edge30]; decide,
   far_out (fun n _ => bg30 _) (-1) (-2) (Or.inr rfl) rfl⟩

theorem right_even {R : Nat} (h : ∀ b, rule R (!b) b b = !rule R b b b) (h0 : rule R false false false = true)
    (h1 : rule R true true true = false) : Edge (cell R) false 2 0 1 :=
  ⟨fun n _ => by
    rw [show 2 * (n : Int) + 0 = ((2 * n : Nat) : Int) by omega, right_edge R h, (bg_alt R h0 h1 n).1]; decide,
   far_out (bg_even_false h0 h1) 1 2 (Or.inl rfl) rfl⟩

theorem R45 : Edge (cell 45) false 2 0 1 := right_even (by decide) (by decide) (by decide)
theorem R75 : Edge (cell 75) false 2 0 1 := right_even (by decide) (by decide) (by decide)
theorem R73 : Edge (cell 73) false 2 0 1 := right_even (by decide) (by decide) (by decide)

theorem L45 : Edge (cell 45) false (-1) 0 (-1) :=
  ⟨fun n _ => by rw [show -1 * (n : Int) + 0 = -(n : Int) by omega, (left45 n).1]; decide,
   fun n _ x hx => (left45 n).2 x (by omega)⟩

theorem L75 : Edge (cell 75) false (-1) 0 (-1) :=
  ⟨fun n _ => by rw [show -1 * (n : Int) + 0 = -(n : Int) by omega, (left75 n).1]; decide,
   fun n _ x hx => (left75 n).2.2 x (by omega)⟩

theorem L73 : Edge (cell 73) false (-2) 0 (-1) :=
  ⟨fun n _ => by
    rw [show -2 * (n : Int) + 0 = -((2 * n : Nat) : Int) by omega, left_edge 73 (by decide),
      (bg_alt 73 (by decide) (by decide) n).1]; decide,
   far_out (bg_even_false (by decide) (by decide)) (-1) (-2) (Or.inr rfl) rfl⟩

theorem bg135_even : ∀ n : Nat, 1 ≤ n → bg 135 (2 * n) = true := by
  intro n hn
  rw [show 2 * n = (2 * n - 1) + 1 by omega]
  exact bg135 _

theorem R135 : Edge (cell 135) true 2 0 1 :=
  ⟨fun n hn => by
    rw [show 2 * (n : Int) + 0 = ((2 * n : Nat) : Int) by omega, right_edge 135 (by decide), bg135_even n hn]; decide,
   far_out bg135_even 1 2 (Or.inl rfl) rfl⟩

theorem L135 : Edge (cell 135) true (-2) 2 (-1) := by
  refine ⟨fun n hn => ?_, fun n hn x hx => ?_⟩
  · rw [show 2 * n = (2 * n - 1) + 1 by omega, negative,
      show -2 * (n : Int) + 2 - 1 = -((2 * n - 1 : Nat) : Int) by omega, edge30]; decide
  · rw [show 2 * n = (2 * n - 1) + 1 by omega, negative, cell_far 30 _ _ (by omega), bg30]; rfl

theorem R86 : Edge (cell 86) false (-(-2)) (-0) (-(-1)) := edge_mirror (R := 30) (by decide) L30
theorem L86 : Edge (cell 86) false (-2) (-0) (-1) := edge_mirror (R := 30) (by decide) R30
theorem R101 : Edge (cell 101) false (-(-1)) (-0) (-(-1)) := edge_mirror (R := 45) (by decide) L45
theorem L101 : Edge (cell 101) false (-2) (-0) (-1) := edge_mirror (R := 45) (by decide) R45
theorem R89 : Edge (cell 89) false (-(-1)) (-0) (-(-1)) := edge_mirror (R := 75) (by decide) L75
theorem L89 : Edge (cell 89) false (-2) (-0) (-1) := edge_mirror (R := 75) (by decide) R75
theorem R149 : Edge (cell 149) true (-(-2)) (-2) (-(-1)) := edge_mirror (R := 135) (by decide) L135
theorem L149 : Edge (cell 149) true (-2) (-0) (-1) := edge_mirror (R := 135) (by decide) R135

/-- 結果 1。縦と横を違う割合で縮める見方には、9 規則とも型がない。枠の動かし方 c は何でもよい。 -/
theorem no_zoom_unequal (R : Nat) (hR : R ∈ [30, 86, 135, 149, 45, 101, 75, 89, 73]) (p q : Nat)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q) (c : Int) : ¬ ZoomType (cell R) p q c := by
  intro Z
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> by_cases hc : c = 1
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L30
  · exact no_zoom_edge hp hq hpq Z (Or.inl rfl) (by omega) R30
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L86
  · exact no_zoom_edge hp hq hpq Z (by omega) (by omega) R86
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L135
  · exact no_zoom_edge hp hq hpq Z (Or.inl rfl) (by omega) R135
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L149
  · exact no_zoom_edge hp hq hpq Z (by omega) (by omega) R149
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L45
  · exact no_zoom_edge hp hq hpq Z (Or.inl rfl) (by omega) R45
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L101
  · exact no_zoom_edge hp hq hpq Z (by omega) (by omega) R101
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L75
  · exact no_zoom_edge hp hq hpq Z (Or.inl rfl) (by omega) R75
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L89
  · exact no_zoom_edge hp hq hpq Z (by omega) (by omega) R89
  · exact no_zoom_edge hp hq hpq Z (Or.inr rfl) (by omega) L73
  · exact no_zoom_edge hp hq hpq Z (Or.inl rfl) (by omega) R73


/-! ## 6. 規則 30、45、75 の斜めの列(no_walk_8.lean の 2〜5 節と同じ) -/

/-! ### 道具

規則 30、45、75 では、次の色が「左のマス」と「中と右のマスから決まる値」の排他的論理和になる(LeftPerm)。
だから、次の段が分かっていれば、前の段を、右の外側から左へ 1 マスずつ決め直せる(unique_left)。
2 つの段が「D 段離れて、D マス右へずれただけ」なら、その 1 段前どうしも同じ関係になる(shift_back)。
これをくり返すと、始めの黒 1 マスまで戻れる(to_start)。 -/

/-- 右端から z 列目の斜めの列。段 t では、マス t - z。z が負なら、光の届いていない外側。 -/
def diag (R : Nat) (z : Int) (t : Nat) : Bool := cell R t (t - z)

/-- 左の隣りが変われば、次の色も必ず変わる規則。 -/
def LeftPerm (R : Nat) : Prop := ∀ c r, rule R true c r = !rule R false c r

theorem perm {R : Nat} (hR : LeftPerm R) (l c r : Bool) : rule R l c r = xor l (rule R false c r) := by
  cases l
  · cases rule R false c r <;> rfl
  · rw [hR]; cases rule R false c r <;> rfl

theorem xor_back (a b : Bool) : a = xor (xor a b) b := by cases a <;> cases b <;> rfl

/-- 次の段の右側から、前の段のマスを 1 つずつ左へ決めていける。 -/
theorem back_cell {R : Nat} (hR : LeftPerm R) (t : Nat) (x : Int) :
    cell R t x = xor (cell R (t + 1) (x + 1)) (rule R false (cell R t (x + 1)) (cell R t (x + 2))) := by
  have h : cell R (t + 1) (x + 1) = rule R (cell R t x) (cell R t (x + 1)) (cell R t (x + 2)) := by
    show rule R (cell R t (x + 1 - 1)) (cell R t (x + 1)) (cell R t (x + 1 + 1)) = _
    rw [show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega]
  rw [h, perm hR]
  exact xor_back _ _

theorem diag_succ {R : Nat} (hR : LeftPerm R) (z : Int) (t : Nat) :
    diag R z (t + 1) = xor (diag R z t) (rule R false (diag R (z - 1) t) (diag R (z - 2) t)) := by
  show rule R (cell R t (((t + 1 : Nat) : Int) - z - 1)) (cell R t (((t + 1 : Nat) : Int) - z))
    (cell R t (((t + 1 : Nat) : Int) - z + 1)) = _
  rw [perm hR]
  simp only [diag]
  rw [show ((t + 1 : Nat) : Int) - z + 1 = (t : Int) - (z - 2) by omega,
    show ((t + 1 : Nat) : Int) - z - 1 = (t : Int) - z by omega,
    show ((t + 1 : Nat) : Int) - z = (t : Int) - (z - 1) by omega]

/-- 前の段を、右の外側から左へ 1 マスずつ決める。右の外側で合っていて、同じ決め方に従うなら、全部で合う。 -/
theorem unique_left {R : Nat} (hR : LeftPerm R) (t : Nat) (Q : Int) (f : Int → Bool) (M : Int)
    (far : ∀ y, M < y → f y = cell R t (y + Q))
    (rec : ∀ y, y ≤ M → f y = xor (cell R (t + 1) (y + 1 + Q)) (rule R false (f (y + 1)) (f (y + 2)))) :
    ∀ y, f y = cell R t (y + Q) := by
  have key : ∀ n : Nat, f (M + 2 - n) = cell R t (M + 2 - n + Q) ∧ f (M + 1 - n) = cell R t (M + 1 - n + Q) := by
    intro n
    induction n with
    | zero => exact ⟨far _ (by omega), far _ (by omega)⟩
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [show M + 2 - ((n + 1 : Nat) : Int) = M + 1 - n by omega]; exact ih.2
      · generalize hy : M + 1 - ((n + 1 : Nat) : Int) = y
        have f1 : f (y + 1) = cell R t (y + 1 + Q) := by
          rw [show y + 1 = M + 1 - n by omega]; exact ih.2
        have f2 : f (y + 2) = cell R t (y + 2 + Q) := by
          rw [show y + 2 = M + 2 - n by omega]; exact ih.1
        rw [rec y (by omega), f1, f2, back_cell hR t (y + Q), show y + Q + 1 = y + 1 + Q by omega,
          show y + Q + 2 = y + 2 + Q by omega]
  intro y
  by_cases hy : M < y
  · exact far y hy
  · have h := (key (M + 2 - y).toNat).1
    rw [show M + 2 - ((M + 2 - y).toNat : Int) = y by omega] at h
    exact h

/-- 2 つの段が、D 段離れて D マスずれただけなら、その 1 段前どうしもそうなっている。 -/
theorem shift_back {R : Nat} (hR : LeftPerm R) (t D : Nat) (hbg : bg R (t + D) = bg R t)
    (h : ∀ x : Int, cell R (t + 1 + D) (x + D) = cell R (t + 1) x) :
    ∀ x : Int, cell R (t + D) (x + D) = cell R t x := by
  have u := unique_left hR t 0 (fun y => cell R (t + D) (y + D)) t
    (fun y hy => by
      show cell R (t + D) (y + D) = cell R t (y + 0)
      rw [cell_far R (t + D) _ (by omega), cell_far R t _ (by omega), hbg])
    (fun y _ => by
      show cell R (t + D) (y + D) = xor (cell R (t + 1) (y + 1 + 0))
        (rule R false (cell R (t + D) (y + 1 + D)) (cell R (t + D) (y + 2 + D)))
      rw [back_cell hR, show t + D + 1 = t + 1 + D by omega, show y + D + 1 = y + 1 + D by omega,
        h (y + 1), show y + D + 2 = y + 2 + D by omega, show y + 1 + 0 = y + 1 by omega])
  intro x
  have := u x
  rw [show x + 0 = x by omega] at this
  exact this

theorem bg_even {R : Nat} (hbg : ∀ t, bg R (t + 2) = bg R t) (t k : Nat) : bg R (t + 2 * k) = bg R t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show t + 2 * (k + 1) = t + 2 * k + 2 by omega, hbg, ih]

/-- 右端からそろえて、T 段目と T + 2Q 段目が全部同じなら、2Q 段目は始めの黒 1 マスを 2Q マス右へずらしたものになる。 -/
theorem to_start {R : Nat} (hR : LeftPerm R) (hbg : ∀ t, bg R (t + 2) = bg R t) (T Q : Nat)
    (h : ∀ z : Nat, diag R z (T + 2 * Q) = diag R z T) :
    ∀ x : Int, cell R (2 * Q) (x + (2 * Q : Nat)) = decide (x = 0) := by
  have top : ∀ x : Int, cell R (T + 2 * Q) (x + (2 * Q : Nat)) = cell R T x := by
    intro x
    by_cases hx : x ≤ T
    · have := h (T - x).toNat
      simp only [diag] at this
      rw [show ((T + 2 * Q : Nat) : Int) - ((T - x).toNat : Int) = x + ((2 * Q : Nat) : Int) by omega,
        show (T : Int) - ((T - x).toNat : Int) = x by omega] at this
      exact this
    · rw [cell_far R _ _ (by omega), cell_far R _ _ (by omega), bg_even hbg]
  have down : ∀ k, k ≤ T → ∀ x : Int, cell R (T - k + 2 * Q) (x + (2 * Q : Nat)) = cell R (T - k) x := by
    intro k
    induction k with
    | zero => intro _ x; exact top x
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      rw [show T - k = T - (k + 1) + 1 by omega] at h1
      exact shift_back hR (T - (k + 1)) (2 * Q) (bg_even hbg _ _) h1
  intro x
  have := down T (Nat.le_refl T) x
  rw [Nat.sub_self, Nat.zero_add] at this
  exact this

/-! ### 規則ごとの最後の一押し

2Q 段目が「黒 1 マスを 2Q マス右へずらしただけ」になることは、どの規則でも起きない。
規則 30 は、左端のマスがいつも黒(edge30)。
規則 75 は、その 1 段前を右から決め直すと、左へ無限に白黒が交互に続く行になる(pre75)。
規則 45 は、2 段前でそうなる(pre45、prepre45)。本当の行は、左の外側が背景の色なので、矛盾する。 -/

theorem end30 (Q : Nat) (hQ : 0 < Q) (h : ∀ x : Int, cell 30 (2 * Q) (x + (2 * Q : Nat)) = decide (x = 0)) : False := by
  have a := h (-(2 * (2 * Q : Nat) : Int))
  rw [show -(2 * ((2 * Q : Nat) : Int)) + ((2 * Q : Nat) : Int) = -((2 * Q : Nat) : Int) by omega, edge30] at a
  exact absurd (of_decide_eq_true a.symm) (by omega)

/-- 規則 75。黒 1 マスの 1 段前は、左へ無限に白黒が交互に続く行でなければならない。 -/
def pre75 (y : Int) : Bool := decide (0 ≤ y) || decide (y % 2 = 0)

theorem pre75_rec (y : Int) (hy : y ≤ -1) :
    pre75 y = xor (decide (y + 1 = 0)) (rule 75 false (pre75 (y + 1)) (pre75 (y + 2))) := by
  by_cases a : y = -1
  · subst a; decide
  · by_cases b : y % 2 = 0
    · have h1 : pre75 y = true := by
        simp only [pre75, Bool.or_eq_true, decide_eq_true_eq]; omega
      have h2 : pre75 (y + 1) = false := by
        simp only [pre75, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have h3 : pre75 (y + 2) = true := by
        simp only [pre75, Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [h1, h2, h3, decide_eq_false (show ¬ (y + 1 = 0) by omega)]; decide
    · have h1 : pre75 y = false := by
        simp only [pre75, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have h2 : pre75 (y + 1) = true := by
        simp only [pre75, Bool.or_eq_true, decide_eq_true_eq]; omega
      have h3 : pre75 (y + 2) = false := by
        simp only [pre75, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [h1, h2, h3, decide_eq_false (show ¬ (y + 1 = 0) by omega)]; decide

theorem end75 (Q : Nat) (hQ : 0 < Q) (h : ∀ x : Int, cell 75 (2 * Q) (x + (2 * Q : Nat)) = decide (x = 0)) : False := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  have bgs := bg_alt 75 (by decide) (by decide) q
  have u := unique_left (R := 75) (fun c r => by cases c <;> cases r <;> decide) (2 * q + 1)
    ((2 * (q + 1) : Nat) : Int) pre75 (-1)
    (fun y hy => by
      rw [cell_far 75 _ _ (by omega), bgs.2]
      simp only [pre75, Bool.or_eq_true, decide_eq_true_eq]; omega)
    (fun y hy => by
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, h (y + 1)]
      exact pre75_rec y hy)
  have a := u (-(4 * (q : Int)) - 5)
  rw [cell_far 75 _ _ (by omega), bgs.2] at a
  have : pre75 (-(4 * (q : Int)) - 5) = false := by
    simp only [pre75, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [this] at a
  exact Bool.false_ne_true a

/-- 規則 45。黒 1 マスの 1 段前は、黒の背景の中に白が 2 マス。 -/
def pre45 (y : Int) : Bool := !(decide (y = -1) || decide (y = -2))

/-- 規則 45。そのもう 1 段前は、左へ無限に白黒が交互に続く行でなければならない。 -/
def prepre45 (y : Int) : Bool :=
  if -1 ≤ y then false else if y = -2 ∨ y = -3 then true else decide (y % 2 = 1)

theorem pre45_rec (y : Int) (hy : y ≤ -1) :
    pre45 y = xor (decide (y + 1 = 0)) (rule 45 false (pre45 (y + 1)) (pre45 (y + 2))) := by
  have e : y = -1 ∨ y = -2 ∨ y = -3 ∨ y = -4 ∨ y ≤ -5 := by omega
  rcases e with rfl | rfl | rfl | rfl | e
  · decide
  · decide
  · decide
  · decide
  · have t : ∀ w : Int, w ≤ -3 → pre45 w = true := by
      intro w hw; simp only [pre45, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [t y (by omega), t (y + 1) (by omega), t (y + 2) (by omega), decide_eq_false (show ¬ (y + 1 = 0) by omega)]
    decide

theorem prepre45_rec (y : Int) (hy : y ≤ -2) :
    prepre45 y = xor (pre45 (y + 1)) (rule 45 false (prepre45 (y + 1)) (prepre45 (y + 2))) := by
  have e : y = -2 ∨ y = -3 ∨ y = -4 ∨ y = -5 ∨ y = -6 ∨ y ≤ -7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | e
  · decide
  · decide
  · decide
  · decide
  · decide
  · have p : pre45 (y + 1) = true := by
      simp only [pre45, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have q : ∀ w : Int, w ≤ -4 → prepre45 w = decide (w % 2 = 1) := by
      intro w hw; simp only [prepre45]; rw [if_neg (by omega), if_neg (by omega)]
    rw [p, q y (by omega), q (y + 1) (by omega), q (y + 2) (by omega)]
    by_cases b : y % 2 = 1
    · rw [decide_eq_true b, decide_eq_false (show ¬ ((y + 1) % 2 = 1) by omega),
        decide_eq_true (show (y + 2) % 2 = 1 by omega)]; decide
    · rw [decide_eq_false b, decide_eq_true (show (y + 1) % 2 = 1 by omega),
        decide_eq_false (show ¬ ((y + 2) % 2 = 1) by omega)]; decide

theorem end45 (Q : Nat) (hQ : 0 < Q) (h : ∀ x : Int, cell 45 (2 * Q) (x + (2 * Q : Nat)) = decide (x = 0)) : False := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  have bgs := bg_alt 45 (by decide) (by decide) q
  have hR : LeftPerm 45 := fun c r => by cases c <;> cases r <;> decide
  have u := unique_left hR (2 * q + 1) ((2 * (q + 1) : Nat) : Int) pre45 (-1)
    (fun y hy => by
      rw [cell_far 45 _ _ (by omega), bgs.2]
      simp only [pre45, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
    (fun y hy => by
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, h (y + 1)]
      exact pre45_rec y hy)
  have v := unique_left hR (2 * q) ((2 * (q + 1) : Nat) : Int) prepre45 (-2)
    (fun y hy => by
      rw [cell_far 45 _ _ (by omega), bgs.1]
      simp only [prepre45]; rw [if_pos (by omega)])
    (fun y hy => by
      rw [← u (y + 1)]
      exact prepre45_rec y hy)
  have a := v (-(4 * (q : Int)) - 5)
  rw [cell_far 45 _ _ (by omega), bgs.1] at a
  have : prepre45 (-(4 * (q : Int)) - 5) = true := by
    simp only [prepre45]; rw [if_neg (by omega), if_neg (by omega)]; exact decide_eq_true (by omega)
  rw [this] at a
  exact Bool.false_ne_true a.symm

/-! ### 規則 30、45、75 -/

/-- 結果を出すのに使う、規則ごとの 3 つの性質。 -/
structure Good (R : Nat) : Prop where
  perm : LeftPerm R
  bg2 : ∀ t, bg R (t + 2) = bg R t
  last : ∀ Q, 0 < Q → (∀ x : Int, cell R (2 * Q) (x + (2 * Q : Nat)) = decide (x = 0)) → False

theorem good30 : Good 30 :=
  ⟨fun c r => by cases c <;> cases r <;> decide, fun t => by rw [bg30, bg30], end30⟩

theorem bg2_of (R : Nat) (h : ∀ b, rule R (rule R b b b) (rule R b b b) (rule R b b b) = b) (t : Nat) :
    bg R (t + 2) = bg R t := h (bg R t)

theorem good45 : Good 45 := ⟨fun c r => by cases c <;> cases r <;> decide, bg2_of 45 (by decide), end45⟩

theorem good75 : Good 75 := ⟨fun c r => by cases c <;> cases r <;> decide, bg2_of 75 (by decide), end75⟩

theorem good {R : Nat} (hR : R ∈ [30, 45, 75]) : Good R := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact good30
  · exact good45
  · exact good75

/-- 右端からそろえて読むと、どの段も、それより偶数段前のどの段とも、どこかで違う。 -/
theorem repeats_never {R : Nat} (G : Good R) (T Q : Nat) (hQ : 0 < Q) :
    ¬ ∀ z : Nat, diag R z (T + 2 * Q) = diag R z T :=
  fun h => G.last Q hQ (to_start G.perm G.bg2 T Q h)

/-! ### それでも、斜めの列は 1 本ずつなら必ずくり返す

右端から z 列目の列は、1 本前と 2 本前の列から決まる(diag_succ)。2 本がくり返せば、z 列目もくり返す。
ただし段数は倍になることがある(twice)。pp が、その段数の上限。 -/

def pp : Nat → Nat
  | 0 => 2
  | 1 => 2
  | k + 2 => 2 * pp (k + 1) * pp k

theorem pp_pos : ∀ k, 0 < pp k
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have a := pp_pos (k + 1)
    have b := pp_pos k
    show 0 < 2 * pp (k + 1) * pp k
    exact Nat.mul_pos (Nat.mul_pos (by decide) a) b

theorem pp_step (m : Nat) : ∃ c, pp (m + 1) = pp m * c := by
  cases m with
  | zero => exact ⟨1, rfl⟩
  | succ m => exact ⟨2 * pp m, by show 2 * pp (m + 1) * pp m = pp (m + 1) * (2 * pp m); rw [Nat.mul_comm 2, Nat.mul_assoc]⟩

theorem pp_dvd (k : Nat) : ∀ m, k ≤ m → ∃ c, pp m = pp k * c := by
  intro m hm
  induction m with
  | zero => exact ⟨1, by rw [show k = 0 by omega]; rfl⟩
  | succ m ih =>
    by_cases e : k = m + 1
    · exact ⟨1, by rw [e, Nat.mul_one]⟩
    · obtain ⟨c, hc⟩ := ih (by omega)
      obtain ⟨d, hd⟩ := pp_step m
      exact ⟨c * d, by rw [hd, hc, Nat.mul_assoc]⟩

theorem iter (f : Nat → Bool) (P : Nat) (h : ∀ t, f (t + P) = f t) (m t : Nat) : f (t + m * P) = f t := by
  induction m with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

theorem iter' (f : Nat → Bool) (P : Nat) (h : ∀ t, f (t + P) = f t) (m t : Nat) : f (t + P * m) = f t := by
  rw [Nat.mul_comm]; exact iter f P h m t

/-- 増え方 d が P ごとにくり返せば、d を足していく列は 2P ごとにくり返す。 -/
theorem twice (b d : Nat → Bool) (P : Nat) (hd : ∀ t, d (t + P) = d t)
    (hb : ∀ t, b (t + 1) = xor (b t) (d t)) (t : Nat) : b (t + 2 * P) = b t := by
  have c : ∀ t, xor (b t) (b (t + P)) = xor (b 0) (b P) := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add]
    | succ t ih =>
      rw [hb, show t + 1 + P = t + P + 1 by omega, hb, hd, ← ih]
      cases b t <;> cases b (t + P) <;> cases d t <;> rfl
  have c1 := c t
  have c2 := c (t + P)
  rw [show t + P + P = t + 2 * P by omega] at c2
  revert c1 c2
  cases b t <;> cases b (t + P) <;> cases b (t + 2 * P) <;> cases xor (b 0) (b P) <;> decide

/-- 右端から z 列目の斜めの列は、pp (z + 2) 段ごとにくり返す。z が負のときは外側で、2 段ごとにくり返す。 -/
theorem diag_period {R : Nat} (G : Good R) :
    ∀ k : Nat, (∀ t, diag R ((k : Int) - 2) (t + pp k) = diag R ((k : Int) - 2) t) ∧
      (∀ t, diag R ((k + 1 : Nat) - 2 : Int) (t + pp (k + 1)) = diag R ((k + 1 : Nat) - 2 : Int) t) := by
  have out : ∀ (z : Int), z < 0 → ∀ t, diag R z t = bg R t := fun z hz t => cell_far R t _ (by omega)
  intro k
  induction k with
  | zero =>
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [out _ (by omega), out _ (by omega)]; exact G.bg2 t
    · rw [out _ (by omega), out _ (by omega)]; exact G.bg2 t
  | succ k ih =>
    refine ⟨ih.2, fun t => ?_⟩
    have e : ((k + 1 + 1 : Nat) : Int) - 2 = (k : Int) := by omega
    rw [e]
    have hd : ∀ t, rule R false (diag R ((k : Int) - 1) (t + pp (k + 1) * pp k)) (diag R ((k : Int) - 2) (t + pp (k + 1) * pp k))
        = rule R false (diag R ((k : Int) - 1) t) (diag R ((k : Int) - 2) t) := by
      intro t
      have h1 : ∀ t, diag R ((k : Int) - 1) (t + pp (k + 1)) = diag R ((k : Int) - 1) t := by
        have := ih.2; rw [show ((k + 1 : Nat) : Int) - 2 = (k : Int) - 1 by omega] at this; exact this
      rw [iter' _ _ h1, iter _ _ ih.1]
    have := twice (diag R k) (fun t => rule R false (diag R ((k : Int) - 1) t) (diag R ((k : Int) - 2) t))
      (pp (k + 1) * pp k) hd (fun t => diag_succ G.perm k t) t
    rw [show 2 * (pp (k + 1) * pp k) = pp (k + 1 + 1) by show _ = 2 * pp (k + 1) * pp k; rw [Nat.mul_assoc]] at this
    exact this

/-- 斜めの列の、くり返しの段数。 -/
def per (z : Int) : Nat := pp (z.toNat + 2)

theorem per_pos (z : Int) : 0 < per z := pp_pos _

theorem diag_per {R : Nat} (G : Good R) (z : Int) : ∀ t, diag R z (t + per z) = diag R z t := by
  intro t
  by_cases hz : z < 0
  · have out : ∀ t, diag R z t = bg R t := fun t => cell_far R t _ (by omega)
    have hp : per z = 2 * 4 := by simp only [per]; rw [show z.toNat = 0 by omega]; rfl
    rw [hp, out, out, bg_even G.bg2]
  · have := (diag_period G (z.toNat + 2)).1 t
    rw [show ((z.toNat + 2 : Nat) : Int) - 2 = z by omega] at this
    exact this

/-- 斜めの列は、k 列目までなら、pp (k + 2) 段ごとに全部そろってくり返す。 -/
theorem diag_upto {R : Nat} (G : Good R) (z : Int) (k : Nat) (h : z.toNat ≤ k) :
    ∀ t, diag R z (t + pp (k + 2)) = diag R z t := by
  obtain ⟨c, hc⟩ := pp_dvd (z.toNat + 2) (k + 2) (by omega)
  intro t
  rw [hc]
  exact iter' _ _ (diag_per G z) c t


/-! ## 7. 縮める見方の型がないこと(2)　縦と横を同じ割合で縮める見方 -/

/-- 段 t の、端から z 列目の斜めの列。σ = 1 なら右端から、σ = -1 なら左端から数える。 -/
def line (F : Nat → Int → Bool) (σ : Int) (z t : Nat) : Bool := F t (σ * ((t : Int) - z))

theorem iter1 (f : Nat → Bool) (P : Nat) (h : ∀ t, 1 ≤ t → f (t + P) = f t) :
    ∀ m t, 1 ≤ t → f (t + m * P) = f t := by
  intro m
  induction m with
  | zero => intro t _; rw [Nat.zero_mul, Nat.add_zero]
  | succ m ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih t ht]

def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem le_sumBelow (f : Nat → Nat) : ∀ n i, i < n → f i ≤ sumBelow f n
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [sumBelow]
    by_cases e : i = n
    · subst e; omega
    · have := le_sumBelow f n i (by omega); omega

theorem samp_alg (σ c P t' i z j o : Int) (h : P * o + j = (σ - c) * i - σ * z + 3 * P) :
    P * ((σ - c) * t' + (o - 3)) + j + c * (P * t' + i) = σ * (P * t' + i - z) := by
  have h1 : P * ((σ - c) * t') = σ * (P * t') - c * (P * t') := by
    rw [Int.mul_left_comm, Int.sub_mul]
  have h2 : P * (o - 3) = P * o - 3 * P := by rw [Int.mul_sub, Int.mul_comm P 3]
  have h3 : (σ - c) * i = σ * i - c * i := Int.sub_mul σ c i
  have h4 : σ * (P * t' + i - z) = σ * (P * t') + σ * i - σ * z := by rw [Int.mul_sub, Int.mul_add]
  rw [Int.mul_add P, h1, h2, Int.mul_add c, h4]
  rw [h3] at h
  omega

theorem r_range {σ c : Int} (hσ : σ = 1 ∨ σ = -1) (hc : c = -1 ∨ c = 0 ∨ c = 1) (P i z : Nat) (hi : i < P) (hz : z ≤ P) :
    0 ≤ (σ - c) * i - σ * z + 3 * P ∧ (σ - c) * i - σ * z + 3 * P < 6 * P := by
  rcases hσ with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> omega

open Classical in
/-- 同じ割合で縮める見方に型があれば、端から z 列目の列は、z ≤ p^k なら p^k · L 段ごとにくり返す。
    L は z によらない。 -/
theorem line_lemma {F : Nat → Int → Bool} {p : Nat} {c σ : Int} (hp : 2 ≤ p)
    (hσ : σ = 1 ∨ σ = -1) (hc : c = -1 ∨ c = 0 ∨ c = 1) (Z : ZoomType F p p c)
    (Lc : Nat → Nat) (hLcpos : ∀ Z0, 0 < Lc Z0)
    (hLc : ∀ Z0 z, z ≤ Z0 → ∀ t, 1 ≤ t → line F σ z (t + Lc Z0) = line F σ z t) :
    ∃ Z0, ∀ k z, z ≤ p ^ k → ∀ t, 1 ≤ t → line F σ z (t + p ^ k * Lc Z0) = line F σ z t := by
  obtain ⟨A, hZ⟩ := Z
  let rr : Nat → Nat → Nat → Nat := fun k i z => ((σ - c) * i - σ * z + 3 * (p ^ k : Nat)).toNat
  let oo : Nat → Nat → Nat → Nat := fun k i z => rr k i z / p ^ k
  let jj : Nat → Nat → Nat → Nat := fun k i z => rr k i z % p ^ k
  let key : Nat → Nat → Nat → Nat := fun k i z => walk p p A k 0 i (jj k i z) * 6 + oo k i z
  let Pw : Nat → Prop := fun idx =>
    ∃ w : Nat × Nat × Nat, w.2.1 < p ^ w.1 ∧ w.2.2 ≤ p ^ w.1 ∧ key w.1 w.2.1 w.2.2 = idx
  let wz : Nat → Nat := fun idx => if h : Pw idx then (Classical.choose h).2.2 else 0
  let Z0 := sumBelow wz (6 * (bound A + 1))
  refine ⟨Z0, ?_⟩
  -- 抜き出した列は、表の形と、ずれの量だけで決まる。
  have samp : ∀ k i z, i < p ^ k → z ≤ p ^ k → ∀ t' : Nat,
      line F σ z (p ^ k * t' + i) = F (p ^ k * t' + i)
        ((p ^ k : Nat) * ((σ - c) * t' + ((oo k i z : Nat) - 3)) + (jj k i z : Nat) + c * ((p ^ k * t' + i : Nat) : Int)) := by
    intro k i z hi hz t'
    unfold line
    have hr := r_range hσ hc (p ^ k) i z hi hz
    have hd := Nat.div_add_mod (rr k i z) (p ^ k)
    have hrr : ((rr k i z : Nat) : Int) = (σ - c) * i - σ * z + 3 * (p ^ k : Nat) := Int.toNat_of_nonneg hr.1
    have hh : ((p ^ k : Nat) : Int) * (oo k i z : Nat) + (jj k i z : Nat) = (σ - c) * i - σ * z + 3 * (p ^ k : Nat) := by
      rw [← hrr, ← hd]; simp only [Int.natCast_add, Int.natCast_mul]
    simp only [Int.natCast_add, Int.natCast_mul]
    rw [samp_alg σ c (p ^ k : Nat) t' i z (jj k i z) (oo k i z) hh]
  have hoo : ∀ k i z, i < p ^ k → z ≤ p ^ k → oo k i z < 6 := by
    intro k i z hi hz
    have hr := r_range hσ hc (p ^ k) i z hi hz
    have hpk := pow_pos' hp k
    show rr k i z / p ^ k < 6
    rw [Nat.div_lt_iff_lt_mul hpk]
    have : ((rr k i z : Nat) : Int) = (σ - c) * i - σ * z + 3 * (p ^ k : Nat) := Int.toNat_of_nonneg hr.1
    omega
  have hjj : ∀ k i z, jj k i z < p ^ k := fun k i z => Nat.mod_lt _ (pow_pos' hp k)
  -- 主な主張：段を p^k ごとに分けた各組で、列は L 段ごとにくり返す。
  have main : ∀ k i z, i < p ^ k → z ≤ p ^ k → ∀ t', 1 ≤ t' →
      line F σ z (p ^ k * (t' + Lc Z0) + i) = line F σ z (p ^ k * t' + i) := by
    intro k i z hi hz t' ht'
    have hkey : key k i z < 6 * (bound A + 1) := by
      have := walk_le p p A k 0 i (jj k i z) (Nat.zero_le _)
      have := hoo k i z hi hz
      show walk p p A k 0 i (jj k i z) * 6 + oo k i z < 6 * (bound A + 1)
      omega
    have hP : Pw (key k i z) := ⟨(k, i, z), hi, hz, rfl⟩
    obtain ⟨hwi, hwz, hwk⟩ := Classical.choose_spec hP
    generalize hw : Classical.choose hP = w at hwi hwz hwk
    obtain ⟨kw, iw, zw⟩ := w
    simp only at hwi hwz hwk
    have hzw : zw ≤ Z0 := by
      have := le_sumBelow wz _ _ hkey
      have e : wz (key k i z) = zw := by simp only [wz, dif_pos hP, hw]
      omega
    have hoo' := hoo k i z hi hz
    have hoow := hoo kw iw zw hwi hwz
    have es : walk p p A kw 0 iw (jj kw iw zw) = walk p p A k 0 i (jj k i z) ∧ oo kw iw zw = oo k i z := by
      simp only [key] at hwk
      omega
    -- 2 つの組の列は同じ。
    have same : ∀ t'', line F σ z (p ^ k * t'' + i) = line F σ zw (p ^ kw * t'' + iw) := by
      intro t''
      rw [samp k i z hi hz, samp kw iw zw hwi hwz, es.2]
      exact (same_shape hp hp hZ hwi (hjj kw iw zw) hi (hjj k i z) es.1 t'' _).symm
    have perw := iter1 (line F σ zw) (Lc Z0) (hLc Z0 zw hzw)
    have hpos : 1 ≤ p ^ kw * t' + iw := by have := Nat.mul_pos (pow_pos' hp kw) ht'; omega
    rw [same, same, Nat.mul_add, Nat.add_right_comm, perw _ _ hpos]
  -- 段の数を p^k で割って、主な主張に戻す。
  have big : ∀ k z, z ≤ p ^ k → ∀ t, p ^ k ≤ t → line F σ z (t + p ^ k * Lc Z0) = line F σ z t := by
    intro k z hz t ht
    have hpk := pow_pos' hp k
    have h1 := Nat.div_add_mod t (p ^ k)
    have h2 : 1 ≤ t / p ^ k := (Nat.le_div_iff_mul_le hpk).mpr (by omega)
    have := main k (t % p ^ k) z (Nat.mod_lt _ hpk) hz (t / p ^ k) h2
    rw [Nat.mul_add, Nat.add_right_comm, h1] at this
    exact this
  intro k z hz t ht
  have own := iter1 (line F σ z) (Lc z) (hLc z z (Nat.le_refl z))
  have hpos := hLcpos z
  have hb : p ^ k ≤ t + p ^ k * Lc z := by
    have : p ^ k ≤ p ^ k * Lc z := Nat.le_mul_of_pos_right _ hpos
    omega
  calc line F σ z (t + p ^ k * Lc Z0)
      = line F σ z (t + p ^ k * Lc Z0 + p ^ k * Lc z) := (own (p ^ k) _ (by omega)).symm
    _ = line F σ z ((t + p ^ k * Lc z) + p ^ k * Lc Z0) := by rw [Nat.add_right_comm]
    _ = line F σ z (t + p ^ k * Lc z) := big k z hz _ hb
    _ = line F σ z t := own (p ^ k) t ht

/-! ## 8. 同じ割合で縮める見方の結論 -/

theorem inv_odd (a : Nat) (ha : a % 2 = 1) : ∀ r : Nat, ∃ N K : Nat, a * N = 1 + K * 2 ^ r
  | 0 => ⟨1, a - 1, by rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one]; omega⟩
  | r + 1 => by
    obtain ⟨N, K, h⟩ := inv_odd a ha r
    rw [Nat.pow_succ]
    generalize 2 ^ r = X at h ⊢
    by_cases hK : K % 2 = 0
    · refine ⟨N, K / 2, ?_⟩
      have e : K / 2 * 2 = K := by omega
      rw [h, Nat.mul_comm X 2, ← Nat.mul_assoc, e]
    · refine ⟨N + X, (K + a) / 2, ?_⟩
      have e : (K + a) / 2 * 2 = K + a := by omega
      rw [Nat.mul_add, h, Nat.mul_comm X 2, ← Nat.mul_assoc, e, Nat.add_mul]
      omega

/-- a が奇数のとき、a · 2^s ごとにも 2^m ごとにもくり返す列は、2^s ごとにくり返す。 -/
theorem odd_period (f : Nat → Bool) (a s m : Nat) (ha : a % 2 = 1)
    (h1 : ∀ t, 1 ≤ t → f (t + a * 2 ^ s) = f t) (h2 : ∀ t, 1 ≤ t → f (t + 2 ^ m) = f t) :
    ∀ t, 1 ≤ t → f (t + 2 ^ s) = f t := by
  intro t ht
  by_cases hms : m ≤ s
  · have e : 2 ^ s = 2 ^ (s - m) * 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel hms]
    rw [e]; exact iter1 f _ h2 _ t ht
  · obtain ⟨N, K, h⟩ := inv_odd a ha (m - s)
    have e : 2 ^ s + K * 2 ^ m = N * (a * 2 ^ s) := by
      have : 2 ^ m = 2 ^ (m - s) * 2 ^ s := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [this, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm N a, h, Nat.add_mul, Nat.one_mul]
    have ht2 : 1 ≤ t + 2 ^ s := Nat.le_trans ht (Nat.le_add_right t _)
    calc f (t + 2 ^ s) = f (t + 2 ^ s + K * 2 ^ m) := (iter1 f (2 ^ m) h2 K (t + 2 ^ s) ht2).symm
      _ = f (t + N * (a * 2 ^ s)) := by rw [Nat.add_assoc, e]
      _ = f t := iter1 f _ h1 N t ht

theorem three_pow_odd : ∀ k : Nat, 3 ^ k % 2 = 1
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, Nat.mul_mod, three_pow_odd k]

def pe : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => 1 + pe (k + 1) + pe k

theorem pp_pow : ∀ k, pp k = 2 ^ pe k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show 2 * pp (k + 1) * pp k = 2 ^ (1 + pe (k + 1) + pe k)
    rw [pp_pow (k + 1), pp_pow k, Nat.pow_add, Nat.pow_add, Nat.pow_one]

theorem exists_pow {p : Nat} (hp : 2 ≤ p) : ∀ z : Nat, ∃ k, z ≤ p ^ k ∧ p ^ k ≤ p * z + p
  | 0 => ⟨0, by rw [Nat.pow_zero]; omega, by rw [Nat.pow_zero]; omega⟩
  | z + 1 => by
    obtain ⟨k, h1, h2⟩ := exists_pow hp z
    by_cases h : z + 1 ≤ p ^ k
    · exact ⟨k, h, by rw [Nat.mul_succ]; omega⟩
    · have e : p ^ k = z := by omega
      have hz : 1 ≤ z := by have := pow_pos' hp k; omega
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ, e]
        have : z * 2 ≤ z * p := Nat.mul_le_mul_left z hp
        omega
      · rw [Nat.pow_succ, e, Nat.mul_comm z p, Nat.mul_succ]; omega

theorem line_linear {F : Nat → Int → Bool} {p : Nat} {c σ : Int} (hp : 2 ≤ p)
    (hσ : σ = 1 ∨ σ = -1) (hc : c = -1 ∨ c = 0 ∨ c = 1) (Z : ZoomType F p p c)
    (Lc : Nat → Nat) (hLcpos : ∀ Z0, 0 < Lc Z0)
    (hLc : ∀ Z0 z, z ≤ Z0 → ∀ t, 1 ≤ t → line F σ z (t + Lc Z0) = line F σ z t) :
    ∃ C, ∀ z, ∃ P, 0 < P ∧ P ≤ C * (z + 1) ∧ ∀ t, 1 ≤ t → line F σ z (t + P) = line F σ z t := by
  obtain ⟨Z0, h⟩ := line_lemma hp hσ hc Z Lc hLcpos hLc
  refine ⟨p * Lc Z0, fun z => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_pow hp z
  refine ⟨p ^ k * Lc Z0, Nat.mul_pos (pow_pos' hp k) (hLcpos Z0), ?_, h k z hk1⟩
  calc p ^ k * Lc Z0 ≤ (p * z + p) * Lc Z0 := Nat.mul_le_mul_right _ hk2
    _ = p * Lc Z0 * (z + 1) := by rw [← Nat.mul_succ, Nat.mul_right_comm]

theorem line_three {F : Nat → Int → Bool} {c σ : Int}
    (hσ : σ = 1 ∨ σ = -1) (hc : c = -1 ∨ c = 0 ∨ c = 1) (Z : ZoomType F 3 3 c)
    (Lc : Nat → Nat) (hLcpos : ∀ Z0, 0 < Lc Z0)
    (hLc : ∀ Z0 z, z ≤ Z0 → ∀ t, 1 ≤ t → line F σ z (t + Lc Z0) = line F σ z t)
    (hpow : ∀ Z0, ∃ s, Lc Z0 = 2 ^ s) :
    ∃ L, 0 < L ∧ ∀ z t, 1 ≤ t → line F σ z (t + L) = line F σ z t := by
  obtain ⟨Z0, h⟩ := line_lemma (by decide) hσ hc Z Lc hLcpos hLc
  obtain ⟨s, hs⟩ := hpow Z0
  refine ⟨Lc Z0, hLcpos Z0, fun z => ?_⟩
  obtain ⟨m, hm⟩ := hpow z
  have h1 : ∀ t, 1 ≤ t → line F σ z (t + 3 ^ z * 2 ^ s) = line F σ z t := by
    rw [← hs]; exact h z z (Nat.le_of_lt (lt_pow (by decide) z))
  have h2 : ∀ t, 1 ≤ t → line F σ z (t + 2 ^ m) = line F σ z t := by
    rw [← hm]; exact hLc z z (Nat.le_refl z)
  rw [hs]
  exact odd_period _ _ _ _ (three_pow_odd z) h1 h2

/-! ### 8 規則の斜めの列を、規則 30、45、75 の斜めの列に戻す -/

theorem lineA (R z t : Nat) : line (cell R) 1 z t = diag R z t := by
  simp only [line, diag, Int.one_mul]

theorem lineM {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (z t : Nat) :
    line (cell R') (-1) z t = diag R z t := by
  simp only [line, diag]
  rw [mirror h, show -(-1 * ((t : Int) - z)) = (t : Int) - z by omega]

theorem lineN (z t : Nat) : line (cell 135) 1 z (t + 1) = !diag 30 z t := by
  simp only [line, diag, Int.one_mul]
  rw [negative, show ((t + 1 : Nat) : Int) - z - 1 = (t : Int) - z by omega]

theorem lineNM (z t : Nat) : line (cell 149) (-1) z (t + 1) = !diag 30 z t := by
  rw [← lineN]
  simp only [line]
  rw [mirror (R := 135) (by decide), show -(-1 * (((t + 1 : Nat) : Int) - z)) = 1 * (((t + 1 : Nat) : Int) - z) by omega]

theorem ext0 (f : Nat → Bool) (P Q : Nat) (hQ : 0 < Q) (hP : ∀ t, 1 ≤ t → f (t + P) = f t)
    (hq : ∀ t, f (t + Q) = f t) : ∀ t, f (t + P) = f t
  | 0 => by
    rw [← hq (0 + P), show 0 + P + Q = Q + P by omega, hP Q hQ, ← hq 0, Nat.zero_add]
  | t + 1 => hP (t + 1) (by omega)

/-- 規則ごとの、もとの規則 B と、斜めの列の数え方。 -/
inductive Kind (R B : Nat) : Prop where
  | same (G : Good B) (e : R = B) : Kind R B
  | flip (G : Good B) (h : ∀ l c r, rule R l c r = rule B r c l) : Kind R B
  | neg (e : R = 135) (eB : B = 30) : Kind R B
  | negflip (e : R = 149) (eB : B = 30) : Kind R B

theorem kind {R B : Nat} (h : (R, B) ∈ [(30, 30), (86, 30), (135, 30), (149, 30), (45, 45), (101, 45), (75, 75), (89, 75)]) :
    Kind R B := by
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_singleton, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Kind.same good30 rfl
  · exact Kind.flip good30 (by decide)
  · exact Kind.neg rfl rfl
  · exact Kind.negflip rfl rfl
  · exact Kind.same good45 rfl
  · exact Kind.flip good45 (by decide)
  · exact Kind.same good75 rfl
  · exact Kind.flip good75 (by decide)

theorem good_of_kind {R B : Nat} (K : Kind R B) : Good B := by
  cases K with
  | same G _ => exact G
  | flip G _ => exact G
  | neg _ eB => subst eB; exact good30
  | negflip _ eB => subst eB; exact good30

/-- 8 規則の、斜めの列の向きと、もとの規則の列とのつながり。 -/
theorem kind_line {R B : Nat} (K : Kind R B) : ∃ σ : Int, (σ = 1 ∨ σ = -1) ∧
    (∀ z : Nat, ∀ P : Nat, (∀ t, diag B z (t + P) = diag B z t) → ∀ t, 1 ≤ t → line (cell R) σ z (t + P) = line (cell R) σ z t) ∧
    (∀ z : Nat, ∀ P : Nat, 0 < P → (∀ t, 1 ≤ t → line (cell R) σ z (t + P) = line (cell R) σ z t) →
      ∀ t, diag B z (t + P) = diag B z t) := by
  have G := good_of_kind K
  cases K with
  | same _ e =>
    subst e
    refine ⟨1, Or.inl rfl, fun z P h t _ => by rw [lineA, lineA]; exact h t, fun z P _ h => ?_⟩
    exact ext0 _ P (per z) (per_pos _) (fun t ht => by rw [← lineA, ← lineA]; exact h t ht) (diag_per G z)
  | flip _ hm =>
    refine ⟨-1, Or.inr rfl, fun z P h t _ => by rw [lineM hm, lineM hm]; exact h t, fun z P _ h => ?_⟩
    exact ext0 _ P (per z) (per_pos _) (fun t ht => by rw [← lineM hm, ← lineM hm]; exact h t ht) (diag_per G z)
  | neg e eB =>
    subst e; subst eB
    refine ⟨1, Or.inl rfl, fun z P h t ht => ?_, fun z P _ h t => ?_⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [show s + 1 + P = (s + P) + 1 by omega, lineN, lineN, h s]
    · have := h (t + 1) (by omega)
      rw [show t + 1 + P = (t + P) + 1 by omega, lineN, lineN] at this
      exact Bool.not_inj this
  | negflip e eB =>
    subst e; subst eB
    refine ⟨-1, Or.inr rfl, fun z P h t ht => ?_, fun z P _ h t => ?_⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [show s + 1 + P = (s + P) + 1 by omega, lineNM, lineNM, h s]
    · have := h (t + 1) (by omega)
      rw [show t + 1 + P = (t + P) + 1 by omega, lineNM, lineNM] at this
      exact Bool.not_inj this

theorem kind_common {R B : Nat} (K : Kind R B) {σ : Int}
    (hto : ∀ z : Nat, ∀ P : Nat, (∀ t, diag B z (t + P) = diag B z t) → ∀ t, 1 ≤ t → line (cell R) σ z (t + P) = line (cell R) σ z t) :
    ∀ Z0 z, z ≤ Z0 → ∀ t, 1 ≤ t → line (cell R) σ z (t + pp (Z0 + 2)) = line (cell R) σ z t :=
  fun Z0 z hz => hto z _ (diag_upto (good_of_kind K) z Z0 (by simp; omega))

/-- 結果 2。8 規則とも、3 段ごと・3 マスごとに縮める見方には型がない。 -/
theorem no_zoom_three (R B : Nat)
    (hRB : (R, B) ∈ [(30, 30), (86, 30), (135, 30), (149, 30), (45, 45), (101, 45), (75, 75), (89, 75)])
    (c : Int) (hc : c = -1 ∨ c = 0 ∨ c = 1) : ¬ ZoomType (cell R) 3 3 c := by
  intro Z
  have K := kind hRB
  obtain ⟨σ, hσ, hto, hfrom⟩ := kind_line K
  obtain ⟨L, hL, h⟩ := line_three hσ hc Z (fun Z0 => pp (Z0 + 2)) (fun _ => pp_pos _) (kind_common K hto)
    (fun Z0 => ⟨pe (Z0 + 2), pp_pow _⟩)
  exact repeats_never (good_of_kind K) 0 L hL (fun z => iter (diag B z) L (hfrom z L hL (h z)) 2 0)

/-- 2 段ごと・2 マスごとの見方などに型があれば、斜めの列のくり返しの段数は、列の番号の定数倍で抑えられる。 -/
theorem zoom_linear (R B : Nat)
    (hRB : (R, B) ∈ [(30, 30), (86, 30), (135, 30), (149, 30), (45, 45), (101, 45), (75, 75), (89, 75)])
    (p : Nat) (hp : 2 ≤ p) (c : Int) (hc : c = -1 ∨ c = 0 ∨ c = 1) (Z : ZoomType (cell R) p p c) :
    ∃ C, ∀ z : Nat, ∃ P, 0 < P ∧ P ≤ C * (z + 1) ∧ ∀ t, diag B z (t + P) = diag B z t := by
  have K := kind hRB
  obtain ⟨σ, hσ, hto, hfrom⟩ := kind_line K
  obtain ⟨C, h⟩ := line_linear hp hσ hc Z (fun Z0 => pp (Z0 + 2)) (fun _ => pp_pos _) (kind_common K hto)
  refine ⟨C, fun z => ?_⟩
  obtain ⟨P, hP, hPC, hper⟩ := h z
  exact ⟨P, hP, hPC, hfrom z P hP hper⟩

/-- 斜めの列のくり返しの段数が、列の番号の何倍よりも速く伸びること。証明されていない。 -/
def Superlinear (B : Nat) : Prop :=
  ∀ C : Nat, ∃ z : Nat, ∀ P : Nat, 0 < P → P ≤ C * (z + 1) → ∃ t : Nat, diag B z (t + P) ≠ diag B z t

/-- 結果 3。それが分かれば、同じ割合で縮める見方(2 段ごと・2 マスごと、4 段ごと・4 マスごとなど)にも型はない。 -/
theorem superlinear_no_zoom (R B : Nat)
    (hRB : (R, B) ∈ [(30, 30), (86, 30), (135, 30), (149, 30), (45, 45), (101, 45), (75, 75), (89, 75)])
    (hS : Superlinear B) (p : Nat) (hp : 2 ≤ p) (c : Int) (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    ¬ ZoomType (cell R) p p c := by
  intro Z
  obtain ⟨C, h⟩ := zoom_linear R B hRB p hp c hc Z
  obtain ⟨z, hz⟩ := hS C
  obtain ⟨P, hP, hPC, hper⟩ := h z
  obtain ⟨t, ht⟩ := hz P hP hPC
  exact ht (hper t)

/-- 結果 4。分かっている側の限界。右端から 4Q 列目までのどこかに、2Q 段ごとにはくり返さない列がある。 -/
theorem periods_at_least (B : Nat) (hB : B ∈ [30, 45, 75]) (Q : Nat) (hQ : 0 < Q) :
    ∃ z : Nat, z ≤ 4 * Q ∧ ∃ t : Nat, diag B z (t + 2 * Q) ≠ diag B z t := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ z : Nat, z ≤ 4 * Q → ∀ t, diag B z (t + 2 * Q) = diag B z t :=
    fun z hz t => Classical.byContradiction (fun h => hne ⟨z, hz, t, h⟩)
  apply repeats_never (good hB) 0 Q hQ
  intro z
  by_cases hz : z ≤ 4 * Q
  · exact hall z hz 0
  · simp only [diag]
    rw [cell_far B _ _ (by omega), cell_far B _ _ (by omega), bg_even (good hB).bg2]

/-! ## 9. 規則 73　両端から 3/7 の所までは、決まった模様になる

右端から z 列目の斜めの列は、1 本前と 2 本前の列から決まる(diag_rec)。規則 73 では、
中のマスが白で右のマスが黒なら、左のマスの色によらず次は白になる。だから、外側の 2 本の列が決まった模様に
落ち着くと、その内側の列も、白にそろえられた所から同じ模様に落ち着く。これを外側から順にたどる。 -/

theorem diag_rec (R : Nat) (z : Int) (t : Nat) :
    diag R z (t + 1) = rule R (diag R z t) (diag R (z - 1) t) (diag R (z - 2) t) := by
  show rule R (cell R t (((t + 1 : Nat) : Int) - z - 1)) (cell R t (((t + 1 : Nat) : Int) - z))
    (cell R t (((t + 1 : Nat) : Int) - z + 1)) = _
  simp only [diag]
  rw [show ((t + 1 : Nat) : Int) - z - 1 = (t : Int) - z by omega,
    show ((t + 1 : Nat) : Int) - z + 1 = (t : Int) - (z - 2) by omega,
    show ((t + 1 : Nat) : Int) - z = (t : Int) - (z - 1) by omega]

def tab73 : List Nat := [5, 3, 1, 10, 9, 8, 5, 12, 4, 10, 6, 2]

def tabBit (r s : Nat) : Bool := (tab73.getD r 0).testBit s

/-- 規則 73 の外側の模様。右端から z 列目(z ≥ 2)、段 t の色。z について 12 列ごと、t について 4 段ごとにくり返す。 -/
def w73 (z t : Nat) : Bool := tabBit ((z - 2) % 12) (t % 4)

theorem tab_rec : ∀ r, r < 12 → ∀ s, s < 4 →
    tabBit r ((s + 1) % 4) = rule 73 (tabBit r s) (tabBit ((r + 11) % 12) s) (tabBit ((r + 10) % 12) s) := by decide

theorem tab_shift : ∀ r, r < 12 → ∀ s, s < 4 → tabBit r s = tabBit ((r + 9) % 12) ((s + 1) % 4) := by decide

def ph (r : Nat) : Nat := (7 * (r / 3) + 3 * (r % 3) + 2) % 4

theorem tab_reset : ∀ r, r < 12 → tabBit ((r + 1) % 12) (ph r) = false ∧ tabBit r (ph r) = true := by decide

theorem tab_two : ∀ s, s < 4 → tabBit 0 ((s + 1) % 4) = rule 73 (tabBit 0 s) false (decide (s % 2 = 0)) := by decide

theorem tab_three : ∀ s, s < 4 → tabBit 1 ((s + 1) % 4) = rule 73 (tabBit 1 s) (tabBit 0 s) false := by decide

theorem w73_rec (z t : Nat) (hz : 4 ≤ z) : w73 z (t + 1) = rule 73 (w73 z t) (w73 (z - 1) t) (w73 (z - 2) t) := by
  have := tab_rec ((z - 2) % 12) (Nat.mod_lt _ (by decide)) (t % 4) (Nat.mod_lt _ (by decide))
  simp only [w73]
  rw [show (t + 1) % 4 = (t % 4 + 1) % 4 by omega, show (z - 1 - 2) % 12 = ((z - 2) % 12 + 11) % 12 by omega,
    show (z - 2 - 2) % 12 = ((z - 2) % 12 + 10) % 12 by omega]
  exact this

theorem w73_shift (z t : Nat) (hz : 5 ≤ z) : w73 z t = w73 (z - 3) (t + 1) := by
  have := tab_shift ((z - 2) % 12) (Nat.mod_lt _ (by decide)) (t % 4) (Nat.mod_lt _ (by decide))
  simp only [w73]
  rw [show (z - 3 - 2) % 12 = ((z - 2) % 12 + 9) % 12 by omega, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega]
  exact this

theorem w73_per (z t : Nat) : w73 z (t + 4) = w73 z t := by
  simp only [w73]; rw [Nat.add_mod_right]

/-- 右端から z 列目が、外側の模様に落ち着く段。 -/
def g73 (z : Nat) : Nat := if z < 4 then 1 else 7 * ((z - 4) / 3) + 3 * ((z - 4) % 3) + 3

theorem g73_ge4 (z : Nat) (h : 4 ≤ z) : g73 z = 7 * ((z - 4) / 3) + 3 * ((z - 4) % 3) + 3 := if_neg (by omega)

theorem g73_lt4 (z : Nat) (h : z < 4) : g73 z = 1 := if_pos h

theorem g73_le (z : Nat) (hz : 2 ≤ z) : 3 * g73 z + 11 ≤ 7 * z := by
  by_cases h : z < 4
  · rw [g73_lt4 z h]; omega
  · rw [g73_ge4 z (by omega)]; omega

theorem g73_mono (z : Nat) (hz : 4 ≤ z) : g73 (z - 1) + 1 ≤ g73 z ∧ g73 (z - 2) + 1 ≤ g73 z := by
  rcases (show z = 4 ∨ z = 5 ∨ 6 ≤ z by omega) with rfl | rfl | h
  · decide
  · decide
  · rw [g73_ge4 z (by omega), g73_ge4 (z - 1) (by omega), g73_ge4 (z - 2) (by omega)]; omega

theorem g73_add12 (z : Nat) (hz : 4 ≤ z) : g73 (z + 12) = g73 z + 28 := by
  rw [g73_ge4 _ (by omega), g73_ge4 _ hz]; omega

theorem g73_period (z : Nat) (hz : 4 ≤ z) : ∀ m : Nat, g73 (z + 12 * m) = g73 z + 28 * m
  | 0 => rfl
  | m + 1 => by rw [show z + 12 * (m + 1) = (z + 12 * m) + 12 by omega, g73_add12 _ (by omega), g73_period z hz m]; omega

theorem reset_small : ∀ z, z < 16 → 4 ≤ z → w73 (z - 1) (g73 z - 1) = false ∧ w73 (z - 2) (g73 z - 1) = true := by
  decide

theorem reset73 (z : Nat) (hz : 4 ≤ z) : w73 (z - 1) (g73 z - 1) = false ∧ w73 (z - 2) (g73 z - 1) = true := by
  obtain ⟨z0, m, rfl, h1, h2⟩ : ∃ z0 m, z = z0 + 12 * m ∧ 4 ≤ z0 ∧ z0 < 16 :=
    ⟨4 + (z - 4) % 12, (z - 4) / 12, by omega, by omega, by omega⟩
  have hs := reset_small z0 h2 h1
  have hg := g73_period z0 h1 m
  have hg1 : 1 ≤ g73 z0 := by rw [g73_ge4 _ h1]; omega
  simp only [w73] at hs ⊢
  rw [hg, show (z0 + 12 * m - 1 - 2) % 12 = (z0 - 1 - 2) % 12 by omega,
    show (z0 + 12 * m - 2 - 2) % 12 = (z0 - 2 - 2) % 12 by omega,
    show (g73 z0 + 28 * m - 1) % 4 = (g73 z0 - 1) % 4 by omega]
  exact hs

theorem bg73 : ∀ t : Nat, bg 73 t = decide (t % 2 = 1)
  | 0 => rfl
  | t + 1 => by
    show rule 73 (bg 73 t) (bg 73 t) (bg 73 t) = _
    rw [bg73 t]
    by_cases h : t % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (show ¬ ((t + 1) % 2 = 1) by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (show (t + 1) % 2 = 1 by omega)]; rfl

theorem diag73_0 (t : Nat) : diag 73 0 t = decide (t % 2 = 0) := by
  simp only [diag, Int.sub_zero]
  rw [right_edge 73 (by decide), bg73]
  by_cases h : t % 2 = 0
  · rw [decide_eq_false (show ¬ (t % 2 = 1) by omega), decide_eq_true h]; rfl
  · rw [decide_eq_true (show t % 2 = 1 by omega), decide_eq_false h]; rfl

theorem diag73_neg (t : Nat) (z : Int) (hz : z < 0) : diag 73 z t = decide (t % 2 = 1) := by
  simp only [diag]; rw [cell_far 73 t _ (by omega), bg73]

theorem diag73_1 : ∀ t, diag 73 1 t = false
  | 0 => rfl
  | t + 1 => by
    rw [diag_rec, diag73_1 t, show ((1 : Int) - 1) = 0 by decide, diag73_0, diag73_neg t _ (by decide)]
    by_cases h : t % 2 = 0
    · rw [decide_eq_true h, decide_eq_false (show ¬ (t % 2 = 1) by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (show t % 2 = 1 by omega)]; rfl

theorem diag73_2 : ∀ t, 1 ≤ t → diag 73 2 t = w73 2 t
  | 0, h => absurd h (by decide)
  | 1, _ => rfl
  | t + 2, _ => by
    rw [diag_rec, diag73_2 (t + 1) (by omega), show ((2 : Int) - 1) = 1 by decide, diag73_1,
      show ((2 : Int) - 2) = 0 by decide, diag73_0]
    have k := tab_two ((t + 1) % 4) (Nat.mod_lt _ (by decide))
    have e1 : (t + 2) % 4 = ((t + 1) % 4 + 1) % 4 := by omega
    have e2 : (t + 1) % 2 = (t + 1) % 4 % 2 := by omega
    show rule 73 (tabBit ((2 - 2) % 12) ((t + 1) % 4)) false (decide ((t + 1) % 2 = 0)) = tabBit ((2 - 2) % 12) ((t + 2) % 4)
    rw [e1, e2]
    exact k.symm

theorem diag73_3 : ∀ t, 1 ≤ t → diag 73 3 t = w73 3 t
  | 0, h => absurd h (by decide)
  | 1, _ => rfl
  | t + 2, _ => by
    rw [diag_rec, diag73_3 (t + 1) (by omega), show ((3 : Int) - 1) = 2 by decide,
      diag73_2 (t + 1) (by omega), show ((3 : Int) - 2) = 1 by decide, diag73_1]
    have k := tab_three ((t + 1) % 4) (Nat.mod_lt _ (by decide))
    have e1 : (t + 2) % 4 = ((t + 1) % 4 + 1) % 4 := by omega
    show rule 73 (tabBit ((3 - 2) % 12) ((t + 1) % 4)) (tabBit ((2 - 2) % 12) ((t + 1) % 4)) false =
      tabBit ((3 - 2) % 12) ((t + 2) % 4)
    rw [e1]
    exact k.symm

theorem rule73_reset (b : Bool) : rule 73 b false true = false := by cases b <;> rfl

/-- 右端から z 列目は、段 g73 z から先、外側の模様 w73 と同じになる。 -/
theorem settle73 : ∀ n : Nat, (∀ t, g73 (n + 2) ≤ t → diag 73 ((n + 2 : Nat) : Int) t = w73 (n + 2) t) ∧
    (∀ t, g73 (n + 3) ≤ t → diag 73 ((n + 3 : Nat) : Int) t = w73 (n + 3) t)
  | 0 => ⟨fun t ht => diag73_2 t (by rw [g73_lt4 _ (by decide)] at ht; exact ht),
          fun t ht => diag73_3 t (by rw [g73_lt4 _ (by decide)] at ht; exact ht)⟩
  | n + 1 => by
    obtain ⟨h2, h3⟩ := settle73 n
    refine ⟨h3, ?_⟩
    have hz : 4 ≤ n + 4 := by omega
    obtain ⟨m1, m2⟩ := g73_mono (n + 4) hz
    obtain ⟨r1, r2⟩ := reset73 (n + 4) hz
    have e1 : ((n + 4 : Nat) : Int) - 1 = ((n + 3 : Nat) : Int) := by omega
    have e2 : ((n + 4 : Nat) : Int) - 2 = ((n + 2 : Nat) : Int) := by omega
    have d1 : n + 4 - 1 = n + 3 := by omega
    have d2 : n + 4 - 2 = n + 2 := by omega
    rw [d1] at m1 r1
    rw [d2] at m2 r2
    have start : diag 73 ((n + 4 : Nat) : Int) (g73 (n + 4)) = w73 (n + 4) (g73 (n + 4)) := by
      have hg : g73 (n + 4) = (g73 (n + 4) - 1) + 1 := by omega
      rw [hg, diag_rec, w73_rec _ _ hz, e1, e2, h3 _ (by omega), h2 _ (by omega), d1, d2, r1, r2,
        rule73_reset, rule73_reset]
    show ∀ t, g73 (n + 4) ≤ t → diag 73 ((n + 4 : Nat) : Int) t = w73 (n + 4) t
    intro t ht
    induction t with
    | zero => have : 1 ≤ g73 (n + 4) := by rw [g73_ge4 _ hz]; omega
              omega
    | succ t ih =>
      by_cases e : t + 1 = g73 (n + 4)
      · rw [e]; exact start
      · have ht' : g73 (n + 4) ≤ t := by omega
        rw [diag_rec, w73_rec _ _ hz, ih ht', e1, e2, h3 _ (by omega), h2 _ (by omega), d1, d2]

/-- 結果 5。規則 73 の右側。右端から z 列目は、7z ≤ 3t の段 t では、外側の模様 w73 と同じ色になる。 -/
theorem outer73 (z t : Nat) (hz : 2 ≤ z) (h : 7 * z ≤ 3 * t) : cell 73 t ((t : Int) - z) = w73 z t := by
  have hg := g73_le z hz
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 2 := ⟨z - 2, by omega⟩
  exact (settle73 n).1 t (by omega)

/-- 結果 5 のつづき。真ん中から 4/7 より外側では、端の 5 マスを除いて、どのマスも 3 段前と同じ色。
    式の t は 3 段前のほうの段なので、そこでは端の 2 マスを除く形(x + 2 ≤ t)になっている。 -/
theorem stationary73 (t : Nat) (x : Int) (h1 : 4 * (t : Int) + 12 ≤ 7 * x) (h2 : x + 2 ≤ t) :
    cell 73 (t + 3) x = cell 73 t x := by
  obtain ⟨z, hz⟩ : ∃ z : Nat, (z : Int) = (t : Int) - x := ⟨((t : Int) - x).toNat, by omega⟩
  have a1 : cell 73 (t + 3) x = cell 73 (t + 3) (((t + 3 : Nat) : Int) - ((z + 3 : Nat) : Int)) := by
    congr 1; omega
  have a2 : cell 73 t x = cell 73 t ((t : Int) - z) := by congr 1; omega
  rw [a1, a2, outer73 (z + 3) (t + 3) (by omega) (by omega), w73_shift _ _ (by omega),
    show z + 3 - 3 = z by omega, show t + 3 + 1 = t + 4 by omega, w73_per, outer73 z t (by omega) (by omega)]

theorem stationary73_left (t : Nat) (x : Int) (h1 : 4 * (t : Int) + 12 ≤ -7 * x) (h2 : -x + 2 ≤ t) :
    cell 73 (t + 3) x = cell 73 t x := by
  have m : ∀ s, cell 73 s x = cell 73 s (-x) := fun s => mirror (R := 73) (by decide) s x
  rw [m, m]
  exact stationary73 t (-x) (by omega) h2

/-- 写しの型(右端)。右端から z₀ マスより内側のどの斜めの列も、十分先の段では、a 段前の b マス右の写しになる。 -/
def CopiesRight (R : Nat) : Prop :=
  ∃ (a : Nat) (b : Int) (z₀ : Nat), 0 < a ∧ ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t : Nat, t₁ ≤ t →
    cell R (t + a) (((t + a : Nat) : Int) - z) = cell R t (((t + a : Nat) : Int) - z + b)

/-- 写しの型(左端)。左端から z₀ マスより内側のどの斜めの列も、十分先の段では、a 段前の b マス左の写しになる。 -/
def CopiesLeft (R : Nat) : Prop :=
  ∃ (a : Nat) (b : Int) (z₀ : Nat), 0 < a ∧ ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t : Nat, t₁ ≤ t →
    cell R (t + a) ((z : Int) - ((t + a : Nat) : Int)) = cell R t ((z : Int) - ((t + a : Nat) : Int) - b)

/-- 結果 5 のつづき。左端からも同じ。 -/
theorem outer73_left (z t : Nat) (hz : 2 ≤ z) (h : 7 * z ≤ 3 * t) : cell 73 t ((z : Int) - t) = w73 z t := by
  rw [mirror (R := 73) (by decide), show -((z : Int) - t) = (t : Int) - z by omega]
  exact outer73 z t hz h

/-- 規則 73 は、両端とも写しの型になる。端から 5 列目より内側のどの斜めの列も、十分先では 3 段前の同じマスの写し。 -/
theorem copies73 : CopiesRight 73 ∧ CopiesLeft 73 := by
  refine ⟨⟨3, 0, 5, by decide, fun z hz => ⟨3 * z, fun t ht => ?_⟩⟩, ⟨3, 0, 5, by decide, fun z hz => ⟨3 * z, fun t ht => ?_⟩⟩⟩
  · rw [Int.add_zero]
    exact stationary73 t _ (by omega) (by omega)
  · rw [Int.sub_zero]
    exact stationary73_left t _ (by omega) (by omega)

/-! ## 10. 使った公理の一覧　sorryAx が出なければ、証明に穴はない -/

#print axioms no_zoom_unequal
#print axioms no_zoom_three
#print axioms zoom_linear
#print axioms superlinear_no_zoom
#print axioms periods_at_least
#print axioms outer73
#print axioms outer73_left
#print axioms stationary73
#print axioms copies73

end Last
