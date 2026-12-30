/-
  v0.9 で型が見つからなかった 9 規則のうち 8 規則には、足す型も、規則 110 のような写しの型もない

  ■ 証明していること(黒 1 マスから始めた模様について)
  1. 規則 30 86 135 149 45 101 75 89 には、足す型がない(9 節)
       no_walk           どの周期 p、どの始まりの段 T、どの型 sh でも、T + p·s 段目の行が、
                         いつも型の s 番目の語になることはない
  2. 同じ 8 規則は、端のそばが前の段の写しにならない(9 節)
       no_copies         規則 30 135 45 75 は、右端のそば
       no_copies_left    規則 86 149 101 89 は、左端のそば
  3. 規則 30、45、75 の、右端から数えた斜めの列(9 節)
       each_repeats      どの列も、ある段数ごとにくり返す
       no_common_period  でも、全部の列に共通する、くり返しの段数はない
       never_repeats     右端からそろえて読むと、どの段も、それより偶数段前のどの段とも、どこかで違う

  ■ 確かめ方
       lean no_walk_8.lean
     Lean 4.13.0。外部パッケージなし。10 秒ほど。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1 節の定義と、9 節の定理の文。途中の証明は Lean が確かめる。

  ■ 出典
     1 節の rule から bg までは、v0.9 の oeis_empirical_15.lean と同じ文。
     写しの型の 2 つの定義は remaining_28.lean と同じ文。規則 110、124、137、193 は、
     この意味で両端とも写しの型になる(remaining_28.lean の copies_both)。
-/

namespace NoWalk

/-! ## 1. 定義 -/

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

/-- 語 v を s 回並べる。 -/
def rep (v : List Bool) : Nat → List Bool
  | 0 => []
  | s + 1 => v ++ rep v s

/-- 足す型 u₀ v₁ˢ u₁ … vₖˢ uₖ。Shape の 1 つ目が u₀、2 つ目が (v₁, u₁), …, (vₖ, uₖ)。 -/
abbrev Blocks := List (List Bool × List Bool)
abbrev Shape := List Bool × Blocks

def tail (s : Nat) : Blocks → List Bool
  | [] => []
  | (v, u) :: bs => rep v s ++ (u ++ tail s bs)

/-- 型の s 番目の語。 -/
def ev (sh : Shape) (s : Nat) : List Bool := sh.1 ++ tail s sh.2

/-- 光の届いていない外側のマスの状態。 -/
def bg (R : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => rule R (bg R t) (bg R t) (bg R t)

/-- 写しの型(右端)。右端から z₀ マスより内側のどの斜めの列も、十分先の段では、a 段前の b マス右の写しになる。 -/
def CopiesRight (R : Nat) : Prop :=
  ∃ (a : Nat) (b : Int) (z₀ : Nat), 0 < a ∧ ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t : Nat, t₁ ≤ t →
    cell R (t + a) (((t + a : Nat) : Int) - z) = cell R t (((t + a : Nat) : Int) - z + b)

/-- 写しの型(左端)。左端から z₀ マスより内側のどの斜めの列も、十分先の段では、a 段前の b マス左の写しになる。 -/
def CopiesLeft (R : Nat) : Prop :=
  ∃ (a : Nat) (b : Int) (z₀ : Nat), 0 < a ∧ ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t : Nat, t₁ ≤ t →
    cell R (t + a) ((z : Int) - ((t + a : Nat) : Int)) = cell R t ((z : Int) - ((t + a : Nat) : Int) - b)

/-! ## 2. 道具

規則 30、45、75 では、次の色が「左のマス」と「中と右のマスから決まる値」の排他的論理和になる(LeftPerm)。
だから、次の段が分かっていれば、前の段を、右の外側から左へ 1 マスずつ決め直せる(unique_left)。
2 つの段が「D 段離れて、D マス右へずれただけ」なら、その 1 段前どうしも同じ関係になる(shift_back)。
これをくり返すと、始めの黒 1 マスまで戻れる(to_start)。 -/

theorem cell_far (R t : Nat) (x : Int) (h : t < x.natAbs) : cell R t x = bg R t := by
  induction t generalizing x with
  | zero => simp only [cell, bg, decide_eq_false_iff_not]; omega
  | succ t ih => simp only [cell, bg, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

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

/-! ## 3. 規則ごとの最後の一押し

2Q 段目が「黒 1 マスを 2Q マス右へずらしただけ」になることは、どの規則でも起きない。
規則 30 は、左端のマスがいつも黒(edge30)。
規則 75 は、その 1 段前を右から決め直すと、左へ無限に白黒が交互に続く行になる(pre75)。
規則 45 は、2 段前でそうなる(pre45、prepre45)。本当の行は、左の外側が背景の色なので、矛盾する。 -/

theorem bg30 (t : Nat) : bg 30 t = false := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [bg, ih]; decide

theorem edge30 (t : Nat) : cell 30 t (-(t : Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 30 (cell 30 t (-((t + 1 : Nat) : Int) - 1)) (cell 30 t (-((t + 1 : Nat) : Int)))
      (cell 30 t (-((t + 1 : Nat) : Int) + 1)) = true
    rw [cell_far 30 t _ (by omega), cell_far 30 t _ (by omega), bg30,
      show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, ih]
    decide

theorem end30 (Q : Nat) (hQ : 0 < Q) (h : ∀ x : Int, cell 30 (2 * Q) (x + (2 * Q : Nat)) = decide (x = 0)) : False := by
  have a := h (-(2 * (2 * Q : Nat) : Int))
  rw [show -(2 * ((2 * Q : Nat) : Int)) + ((2 * Q : Nat) : Int) = -((2 * Q : Nat) : Int) by omega, edge30] at a
  exact absurd (of_decide_eq_true a.symm) (by omega)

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

/-! ## 4. 規則 30、45、75 -/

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

/-! ## 5. それでも、斜めの列は 1 本ずつなら必ずくり返す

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

/-! ## 6. 足す型なら、右端のそばは落ち着く

型の語は、s が増えると、右端のそばが同じまま長くなる(tail_grows)。だから、T + p·s 段目の右端から z 列目は、
s が z より大きければ変わらない(walk_steady)。一方で列はくり返すので、s によらず同じになり、
T 段目と T + 2p 段目が右端からそろえて全部同じになる(steady_two)。これは 4 節で起きないと示した。 -/

theorem seg_length (R t : Nat) : ∀ (n : Nat) (x : Int), (seg R t x n).length = n
  | 0, _ => rfl
  | n + 1, x => by simp only [seg, List.length_cons, seg_length R t n (x + 1)]

theorem seg_add (R t : Nat) (x : Int) (m n : Nat) :
    seg R t x (m + n) = seg R t x m ++ seg R t (x + m) n := by
  induction m generalizing x with
  | zero => simp [seg]
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    have e2 : x + 1 + (m : Int) = x + ((m + 1 : Nat) : Int) := by omega
    rw [e, seg, seg, ih (x + 1), e2, List.cons_append]

theorem seg_same {R R' t t' : Nat} : ∀ (n : Nat) (x x' : Int), seg R t x n = seg R' t' x' n →
    ∀ i : Nat, i < n → cell R t (x + i) = cell R' t' (x' + i)
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, x', h, i, hi => by
    have h' := List.cons.inj h
    cases i with
    | zero => simpa using h'.1
    | succ i =>
      have := seg_same n (x + 1) (x' + 1) h'.2 i (by omega)
      rw [show x + 1 + (i : Int) = x + ((i + 1 : Nat) : Int) by omega,
        show x' + 1 + (i : Int) = x' + ((i + 1 : Nat) : Int) by omega] at this
      exact this

theorem row_length (R t : Nat) : (row R t).length = 2 * t + 1 := seg_length R t _ _

theorem row_end (R t : Nat) (A Y : List Bool) (h : row R t = A ++ Y) :
    seg R t ((t : Int) + 1 - Y.length) Y.length = Y := by
  have hl := row_length R t
  rw [h, List.length_append] at hl
  have h2 : row R t = seg R t (-(t : Int)) A.length ++ seg R t (-(t : Int) + A.length) Y.length := by
    rw [← seg_add]; simp only [row]; rw [hl]
  rw [h] at h2
  have := (List.append_inj' h2 (by rw [seg_length])).2
  rw [show -(t : Int) + (A.length : Int) = (t : Int) + 1 - Y.length by omega] at this
  exact this.symm

theorem ends_same (R t1 t2 : Nat) (A B Y : List Bool) (h1 : row R t1 = A ++ Y) (h2 : row R t2 = B ++ Y)
    (z : Nat) (hz : z < Y.length) : cell R t1 ((t1 : Int) - z) = cell R t2 ((t2 : Int) - z) := by
  have e := (row_end R t1 A Y h1).trans (row_end R t2 B Y h2).symm
  have := seg_same _ _ _ e (Y.length - 1 - z) (by omega)
  rw [show (t1 : Int) + 1 - Y.length + ((Y.length - 1 - z : Nat) : Int) = (t1 : Int) - z by omega,
    show (t2 : Int) + 1 - Y.length + ((Y.length - 1 - z : Nat) : Int) = (t2 : Int) - z by omega] at this
  exact this

theorem rep_length (v : List Bool) : ∀ s, (rep v s).length = v.length * s
  | 0 => rfl
  | s + 1 => by simp only [rep, List.length_append, rep_length v s, Nat.mul_succ]; omega

/-- 型の語は、s によらず同じか、s 番目と s + 1 番目が長さ s 以上の同じ末尾で終わるか、のどちらか。 -/
theorem tail_grows : ∀ bs : Blocks, (∀ s, tail s bs = tail 0 bs) ∨
    (∀ s, ∃ A B Y : List Bool, tail s bs = A ++ Y ∧ tail (s + 1) bs = B ++ Y ∧ s ≤ Y.length)
  | [] => Or.inl fun _ => rfl
  | (v, u) :: bs => by
    rcases tail_grows bs with h | h
    · cases v with
      | nil =>
        left; intro s
        simp only [tail, h s]
        rw [show rep [] s = [] by induction s with | zero => rfl | succ s ih => simp [rep, ih]]
        rfl
      | cons c w =>
        right; intro s
        refine ⟨[], c :: w, rep (c :: w) s ++ (u ++ tail 0 bs), ?_, ?_, ?_⟩
        · simp only [tail, h s, List.nil_append]
        · simp only [tail, h (s + 1), rep, List.append_assoc]
        · simp only [List.length_append, rep_length, List.length_cons]
          have : s ≤ (w.length + 1) * s := Nat.le_mul_of_pos_left s (by omega)
          omega
    · right; intro s
      obtain ⟨A, B, Y, h1, h2, h3⟩ := h s
      exact ⟨rep v s ++ (u ++ A), rep v (s + 1) ++ (u ++ B), Y,
        by simp only [tail, h1, List.append_assoc], by simp only [tail, h2, List.append_assoc], h3⟩

/-- 右端から z 列目は、s が z より大きければ、s 番目と s + 1 番目で同じ色になる。 -/
def Steady (R T p : Nat) : Prop :=
  ∀ z s : Nat, z < s → diag R z (T + p * s) = diag R z (T + p * (s + 1))

theorem walk_steady (R T p : Nat) (sh : Shape) (hp : 0 < p) (h : ∀ s, row R (T + p * s) = ev sh s) :
    Steady R T p := by
  rcases tail_grows sh.2 with hc | hg
  · have e : row R (T + p * 1) = row R (T + p * 0) := by rw [h, h]; simp only [ev, hc 1, hc 0]
    have := congrArg List.length e
    rw [row_length, row_length] at this
    omega
  · intro z s hzs
    obtain ⟨A, B, Y, h1, h2, h3⟩ := hg s
    have r1 : row R (T + p * s) = (sh.1 ++ A) ++ Y := by rw [h, ev, h1, List.append_assoc]
    have r2 : row R (T + p * (s + 1)) = (sh.1 ++ B) ++ Y := by rw [h, ev, h2, List.append_assoc]
    exact ends_same R _ _ _ _ Y r1 r2 z (by omega)

/-- 落ち着く列は、くり返しと合わせると、2 周期離れた所で同じになる。 -/
theorem steady_two {R : Nat} (G : Good R) (T p : Nat) (hS : Steady R T p) :
    ∀ z : Nat, diag R z (T + 2 * p) = diag R z T := by
  intro z
  let F : Nat → Bool := fun s => diag R z (T + p * s)
  have later : ∀ j, F (z + 1 + j) = F (z + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show diag R z (T + p * (z + 1 + (j + 1))) = _
      rw [show z + 1 + (j + 1) = z + 1 + j + 1 by omega, ← hS z (z + 1 + j) (by omega)]
      exact ih
  have perF : ∀ s, F (s + per z) = F s := by
    intro s
    show diag R z (T + p * (s + per z)) = diag R z (T + p * s)
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm p (per z)]
    exact iter' _ _ (diag_per G z) p _
  have all : ∀ s, F s = F (z + 1) := by
    intro s
    rw [← iter F (per z) perF (z + 1) s]
    have hle : z + 1 ≤ (z + 1) * per z := Nat.le_mul_of_pos_right _ (per_pos z)
    rw [show s + (z + 1) * per z = z + 1 + (s + (z + 1) * per z - (z + 1)) by omega]
    exact later _
  have a := all 0
  have b := all 2
  simp only [F, Nat.mul_zero, Nat.add_zero] at a b
  rw [Nat.mul_comm 2 p, b, a]

theorem no_walk_core {R : Nat} (G : Good R) (T p : Nat) (sh : Shape) (hp : 0 < p) :
    ¬ ∀ s, row R (T + p * s) = ev sh s :=
  fun h => repeats_never G T p hp (steady_two G T p (walk_steady R T p sh hp h))

/-! ## 7. 写しの型なら、斜めの列のくり返しの長さがそろってしまう

写しの型では、z 列目が、先の方で、別の列(または同じ列)を a 段ずらしたものと一致する。
くり返す列と一致する列は、同じ段数でくり返す(take_period)。これを内側へ、または外側へたどると、
全部の列が共通の段数でくり返すことになる。これも 4 節で起きないと示した。 -/

/-- 先の方で、くり返す列 g を a 段ずらしたものと一致する列 f は、g と同じ段数でくり返す。 -/
theorem take_period (f g : Nat → Bool) (P L a t₁ : Nat) (hP : 0 < P) (hf : ∀ t, f (t + P) = f t)
    (hg : ∀ t, g (t + L) = g t) (h : ∀ t, t₁ ≤ t → f (t + a) = g t) : ∀ t, f (t + L) = f t := by
  intro t
  have hk : t₁ + a ≤ (t₁ + a) * P := Nat.le_mul_of_pos_right _ hP
  have e1 := iter f P hf (t₁ + a) (t + L)
  have e2 := iter f P hf (t₁ + a) t
  have u1 : t + L + (t₁ + a) * P = (t + (t₁ + a) * P - a) + L + a := by omega
  have u2 : t + (t₁ + a) * P = (t + (t₁ + a) * P - a) + a := by omega
  rw [u1] at e1
  rw [u2] at e2
  rw [← e1, ← e2, h _ (by omega), h _ (by omega), hg]

theorem take_period' (f g : Nat → Bool) (P L a t₁ : Nat) (hP : 0 < P) (hf : ∀ t, f (t + P) = f t)
    (hg : ∀ t, g (t + L) = g t) (h : ∀ t, t₁ ≤ t → f t = g (t + a)) : ∀ t, f (t + L) = f t := by
  intro t
  have hk : t₁ ≤ t₁ * P := Nat.le_mul_of_pos_right _ hP
  rw [← iter f P hf t₁ (t + L), ← iter f P hf t₁ t, h _ (by omega), h _ (by omega),
    show t + L + t₁ * P + a = t + t₁ * P + a + L by omega, hg]

theorem take_period_self (f : Nat → Bool) (P a t₁ : Nat) (hP : 0 < P) (hf : ∀ t, f (t + P) = f t)
    (h : ∀ t, t₁ ≤ t → f (t + a) = f t) : ∀ t, f (t + a) = f t := by
  intro t
  have hk : t₁ ≤ t₁ * P := Nat.le_mul_of_pos_right _ hP
  rw [← iter f P hf t₁ (t + a), ← iter f P hf t₁ t, show t + a + t₁ * P = t + t₁ * P + a by omega,
    h _ (by omega)]

theorem period_mul (f : Nat → Bool) (P c : Nat) (h : ∀ t, f (t + P) = f t) : ∀ t, f (t + P * c) = f t :=
  iter' f P h c

theorem no_copies_core {R : Nat} (G : Good R) : ¬ CopiesRight R := by
  intro ⟨a, b, z₀, ha, hc⟩
  -- 写しを、斜めの列どうしの関係に書き直す。
  have hc' : ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t, t₁ ≤ t →
      diag R z (t + a) = diag R ((z : Int) - (a + b)) t := by
    intro z hz
    obtain ⟨t₁, h⟩ := hc z hz
    refine ⟨t₁, fun t ht => ?_⟩
    have := h t ht
    simp only [diag]
    rw [show (t : Int) - ((z : Int) - (a + b)) = ((t + a : Nat) : Int) - z + b by omega]
    exact this
  -- どの列も、同じ L 段ごとにくり返すことを示す。
  have common : ∃ L, 0 < L ∧ ∀ z : Nat, ∀ t, diag R z (t + L) = diag R z t := by
    by_cases d0 : (a : Int) + b = 0
    · -- 同じ列の写し。どの列も a 段ごとにくり返す。
      refine ⟨pp (z₀ + 2) * a, Nat.mul_pos (pp_pos _) ha, fun z => ?_⟩
      by_cases hz : z < z₀
      · obtain ⟨c, hc⟩ := pp_dvd (z + 2) (z₀ + 2) (by omega)
        rw [hc, Nat.mul_assoc]
        exact period_mul _ _ _ (diag_upto G z z (by omega))
      · obtain ⟨t₁, h⟩ := hc' z (by omega)
        rw [show (z : Int) - (a + b) = z by omega] at h
        have pa := take_period_self (diag R z) (per z) a t₁ (per_pos z) (diag_per G z) h
        rw [Nat.mul_comm]
        exact period_mul _ _ _ pa
    · by_cases dpos : 0 < (a : Int) + b
      · -- 右へ寄った列の写し。内側の列は、外側の列と同じ段数でくり返す。
        refine ⟨pp (z₀ + 2) * 2, Nat.mul_pos (pp_pos _) (by decide), ?_⟩
        have key : ∀ n z : Nat, z ≤ n → ∀ t, diag R z (t + pp (z₀ + 2) * 2) = diag R z t := by
          intro n
          induction n with
          | zero =>
            intro z hz
            by_cases h0 : z < z₀
            · exact period_mul _ _ _ (diag_upto G z z₀ (by omega))
            · obtain ⟨t₁, h⟩ := hc' z (by omega)
              have hg : ∀ t, diag R ((z : Int) - (a + b)) (t + pp (z₀ + 2) * 2) = diag R ((z : Int) - (a + b)) t := by
                intro t
                simp only [diag]
                rw [cell_far R _ _ (by omega), cell_far R _ _ (by omega), Nat.mul_comm, bg_even G.bg2]
              exact take_period _ _ _ _ _ _ (per_pos z) (diag_per G z) hg h
          | succ n ih =>
            intro z hz
            by_cases h0 : z < z₀
            · exact period_mul _ _ _ (diag_upto G z z₀ (by omega))
            · obtain ⟨t₁, h⟩ := hc' z (by omega)
              have hg : ∀ t, diag R ((z : Int) - (a + b)) (t + pp (z₀ + 2) * 2) = diag R ((z : Int) - (a + b)) t := by
                by_cases hn : (z : Int) - (a + b) < 0
                · intro t
                  simp only [diag]
                  rw [cell_far R _ _ (by omega), cell_far R _ _ (by omega), Nat.mul_comm, bg_even G.bg2]
                · have := ih ((z : Int) - (a + b)).toNat (by omega)
                  rw [show ((((z : Int) - (a + b)).toNat : Nat) : Int) = (z : Int) - (a + b) by omega] at this
                  exact this
              exact take_period _ _ _ _ _ _ (per_pos z) (diag_per G z) hg h
        exact fun z => key z z (Nat.le_refl z)
      · -- 左へ寄った列の写し。外側の列は、内側の列と同じ段数でくり返す。
        let e := (-((a : Int) + b)).toNat
        have he : (e : Int) = -((a : Int) + b) := by omega
        refine ⟨pp (z₀ + e + 2), pp_pos _, ?_⟩
        have key : ∀ n w : Nat, w ≤ n → ∀ t, diag R w (t + pp (z₀ + e + 2)) = diag R w t := by
          intro n
          induction n with
          | zero =>
            intro w hw
            by_cases h0 : w < z₀ + e
            · exact diag_upto G w (z₀ + e) (by omega)
            · omega
          | succ n ih =>
            intro w hw
            by_cases h0 : w < z₀ + e
            · exact diag_upto G w (z₀ + e) (by omega)
            · obtain ⟨t₁, h⟩ := hc' (w - e) (by omega)
              have h' : ∀ t, t₁ ≤ t → diag R w t = diag R ((w - e : Nat) : Int) (t + a) := by
                intro t ht
                rw [h t ht, show ((w - e : Nat) : Int) - (a + b) = (w : Int) by omega]
              exact take_period' _ _ _ _ _ _ (per_pos w) (diag_per G w) (ih (w - e) (by omega)) h'
        exact fun z => key z z (Nat.le_refl z)
  obtain ⟨L, hL, h⟩ := common
  exact repeats_never G 0 L hL (fun z => iter (diag R z) L (h z) 2 0)

/-! ## 8. 残りの 5 規則は、規則 30、45、75 の裏返しと白黒反転 -/

/-- 左右を入れ替えた規則は、左右を入れ替えた模様になる。 -/
theorem mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) (x : Int) :
    cell R' t x = cell R t (-x) := by
  induction t generalizing x with
  | zero => exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    simp only [cell, h, ih]
    rw [show -(x - 1) = -x + 1 by omega, show -(x + 1) = -x - 1 by omega]

theorem seg_mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) :
    ∀ (n : Nat) (x : Int), (seg R' t x n).reverse = seg R t (-(x + n) + 1) n
  | 0, _ => rfl
  | n + 1, x => by
    rw [seg, List.reverse_cons, seg_mirror h t n (x + 1), seg_add, mirror h]
    rw [show -(x + 1 + (n : Int)) + 1 = -(x + ((n + 1 : Nat) : Int)) + 1 by omega,
      show -(x + ((n + 1 : Nat) : Int)) + 1 + (n : Int) = -x by omega]
    rfl

theorem row_mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) :
    (row R' t).reverse = row R t := by
  simp only [row]
  rw [seg_mirror h, show -(-(t : Int) + ((2 * t + 1 : Nat) : Int)) + 1 = -(t : Int) by omega]

theorem rep_comm (v : List Bool) : ∀ s, rep v s ++ v = v ++ rep v s
  | 0 => by simp [rep]
  | s + 1 => by simp only [rep, List.append_assoc, rep_comm v s]

theorem rep_reverse (v : List Bool) : ∀ s, (rep v s).reverse = rep v.reverse s
  | 0 => rfl
  | s + 1 => by rw [rep, List.reverse_append, rep_reverse v s, rep_comm, rep]

theorem tail_append (s : Nat) : ∀ bs cs : Blocks, tail s (bs ++ cs) = tail s bs ++ tail s cs
  | [], _ => rfl
  | (v, u) :: bs, cs => by
    show rep v s ++ (u ++ tail s (bs ++ cs)) = (rep v s ++ (u ++ tail s bs)) ++ tail s cs
    rw [tail_append s bs cs, List.append_assoc, List.append_assoc]

/-- 型を右から読み直す。 -/
def flip (u : List Bool) : Blocks → Shape
  | [] => (u.reverse, [])
  | (v, w) :: bs => ((flip w bs).1, (flip w bs).2 ++ [(v.reverse, u.reverse)])

theorem flip_ok (s : Nat) : ∀ (bs : Blocks) (u : List Bool), (u ++ tail s bs).reverse = ev (flip u bs) s
  | [], u => by simp [tail, flip, ev]
  | (v, w) :: bs, u => by
    have ih := flip_ok s bs w
    simp only [tail, flip, ev] at ih ⊢
    rw [List.reverse_append, List.reverse_append, ih, rep_reverse, tail_append]
    simp only [tail, List.append_assoc, List.append_nil]

/-- 裏返しの規則に足す型があれば、元の規則にも足す型がある。 -/
theorem walk_mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (T p : Nat) (sh : Shape)
    (hw : ∀ s, row R' (T + p * s) = ev sh s) : ∀ s, row R (T + p * s) = ev (flip sh.1 sh.2) s := by
  intro s
  rw [← row_mirror h, hw, ev, flip_ok]

theorem copies_mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (hc : CopiesLeft R') :
    CopiesRight R := by
  obtain ⟨a, b, z₀, ha, hc⟩ := hc
  refine ⟨a, b, z₀, ha, fun z hz => ?_⟩
  obtain ⟨t₁, h1⟩ := hc z hz
  refine ⟨t₁, fun t ht => ?_⟩
  have := h1 t ht
  rw [mirror h, mirror h] at this
  rw [show ((t + a : Nat) : Int) - z = -((z : Int) - ((t + a : Nat) : Int)) by omega,
    show -((z : Int) - ((t + a : Nat) : Int)) + b = -((z : Int) - ((t + a : Nat) : Int) - b) by omega]
  exact this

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

theorem diag_negative (z : Int) (t : Nat) : diag 135 z (t + 1) = !diag 30 z t := by
  simp only [diag]
  rw [negative, show ((t + 1 : Nat) : Int) - z - 1 = (t : Int) - z by omega]

theorem steady_later (R T p : Nat) (h : Steady R T p) : Steady R (T + p) p := by
  intro z s hz
  have := h z (s + 1) (by omega)
  rw [show T + p + p * s = T + p * (s + 1) by rw [Nat.mul_succ]; omega,
    show T + p + p * (s + 1) = T + p * (s + 1 + 1) by rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ]; omega]
  exact this

theorem steady_negative (T p : Nat) (h : Steady 135 (T + 1) p) : Steady 30 T p := by
  intro z s hz
  have := h z s hz
  rw [show T + 1 + p * s = T + p * s + 1 by omega, show T + 1 + p * (s + 1) = T + p * (s + 1) + 1 by omega,
    diag_negative, diag_negative] at this
  exact Bool.not_inj this

theorem copies_negative (h : CopiesRight 135) : CopiesRight 30 := by
  obtain ⟨a, b, z₀, ha, hc⟩ := h
  refine ⟨a, b, z₀, ha, fun z hz => ?_⟩
  obtain ⟨t₁, h1⟩ := hc z hz
  refine ⟨t₁, fun t ht => ?_⟩
  have := h1 (t + 1) (by omega)
  rw [show t + 1 + a = t + a + 1 by omega, negative, negative] at this
  rw [show ((t + a + 1 : Nat) : Int) - z - 1 = ((t + a : Nat) : Int) - z by omega,
    show ((t + a + 1 : Nat) : Int) - z + b - 1 = ((t + a : Nat) : Int) - z + b by omega] at this
  exact Bool.not_inj this

theorem no_walk135 (T p : Nat) (sh : Shape) (hp : 0 < p) : ¬ ∀ s, row 135 (T + p * s) = ev sh s := by
  intro h
  have S := steady_later 135 T p (walk_steady 135 T p sh hp h)
  rw [show T + p = (T + p - 1) + 1 by omega] at S
  exact repeats_never good30 _ p hp (steady_two good30 _ p (steady_negative _ p S))

/-! ## 9. 結果 -/

/-- 8 規則には、どの周期 p、どの始まりの段 T でも、足す型がない。 -/
theorem no_walk (R : Nat) (hR : R ∈ [30, 86, 135, 149, 45, 101, 75, 89]) (T p : Nat) (sh : Shape)
    (hp : 0 < p) : ¬ ∀ s, row R (T + p * s) = ev sh s := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_walk_core good30 T p sh hp
  · exact fun h => no_walk_core good30 T p _ hp (walk_mirror (R := 30) (by decide) T p sh h)
  · exact no_walk135 T p sh hp
  · exact fun h => no_walk135 T p _ hp (walk_mirror (R := 135) (by decide) T p sh h)
  · exact no_walk_core good45 T p sh hp
  · exact fun h => no_walk_core good45 T p _ hp (walk_mirror (R := 45) (by decide) T p sh h)
  · exact no_walk_core good75 T p sh hp
  · exact fun h => no_walk_core good75 T p _ hp (walk_mirror (R := 75) (by decide) T p sh h)

/-- 4 規則は、右端のそばが前の段の写しにならない。 -/
theorem no_copies (R : Nat) (hR : R ∈ [30, 135, 45, 75]) : ¬ CopiesRight R := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact no_copies_core good30
  · exact fun h => no_copies_core good30 (copies_negative h)
  · exact no_copies_core good45
  · exact no_copies_core good75

/-- その裏返しの 4 規則は、左端のそばが前の段の写しにならない。 -/
theorem no_copies_left (R : Nat) (hR : R ∈ [86, 149, 101, 89]) : ¬ CopiesLeft R := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact fun h => no_copies_core good30 (copies_mirror (R := 30) (by decide) h)
  · exact fun h => no_copies_core good30 (copies_negative (copies_mirror (R := 135) (by decide) h))
  · exact fun h => no_copies_core good45 (copies_mirror (R := 45) (by decide) h)
  · exact fun h => no_copies_core good75 (copies_mirror (R := 75) (by decide) h)

/-- 規則 30、45、75。右端から z 列目の斜めの列は、どれも、ある段数ごとにくり返す。 -/
theorem each_repeats (R : Nat) (hR : R ∈ [30, 45, 75]) (z : Nat) :
    ∃ P, 0 < P ∧ ∀ t, cell R (t + P) (((t + P : Nat) : Int) - z) = cell R t ((t : Int) - z) :=
  ⟨per z, per_pos z, diag_per (good hR) z⟩

/-- 規則 30、45、75。でも、全部の斜めの列に共通する、くり返しの段数はない。 -/
theorem no_common_period (R : Nat) (hR : R ∈ [30, 45, 75]) :
    ¬ ∃ P, 0 < P ∧ ∀ z t : Nat, cell R (t + P) (((t + P : Nat) : Int) - z) = cell R t ((t : Int) - z) := by
  intro ⟨P, hP, h⟩
  exact repeats_never (good hR) 0 P hP (fun z => iter (diag R z) P (h z) 2 0)

/-- 規則 30、45、75。右端からそろえて読むと、どの段も、それより偶数段前のどの段とも、どこかで違う。 -/
theorem never_repeats (R : Nat) (hR : R ∈ [30, 45, 75]) (T Q : Nat) (hQ : 0 < Q) :
    ¬ ∀ z : Nat, cell R (T + 2 * Q) (((T + 2 * Q : Nat) : Int) - z) = cell R T ((T : Int) - z) :=
  repeats_never (good hR) T Q hQ

/-! ## 10. 使った公理の一覧　sorryAx が出なければ、証明に穴はない -/

#print axioms no_walk
#print axioms no_copies
#print axioms no_copies_left
#print axioms each_repeats
#print axioms no_common_period
#print axioms never_repeats

end NoWalk
