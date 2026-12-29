/-
  正四面体から見た、残りの 9 規則

  上の段の左・真ん中・右の 3 マスの白黒(8 通り)を、立方体の 8 つの角と見る。
  黒の数が偶数の 4 つの角は正四面体になり、そこでだけ黒を出す規則が 105。奇数の 4 つの角なら 150。

  ■ 証明していること
  1. 残りの 9 規則は、正四面体の角を 1 つ辺に沿ってずらすか、1 つ削った形(1 節)
       regular              2 つの 4 つ組は、どの 2 つの角も 2 か所だけ違う(正四面体)
       slide30 ほか 8 つ      30 86 135 149 45 101 75 89 は、150 か 105 の角を 1 つ隣の角へずらした形
       cut73                73 は、105 の角(黒・白・黒)を 1 つ削った形
  2. 規則 73 では、白・黒・黒・白の 4 マスは、外が何色でも次の段も同じ(2 節)
       wall_stays, wall_forever
       wall105              規則 105 では、壁の左隣の白が、その左が黒なら黒に変わる(だから壁にならない)
  3. 黒 1 マスから始めると、規則 73 では、どの段でも、左隣と色が違うマスは、
     偶数番目なら黒、奇数番目なら白(3 節)
       inv                  4 マスの窓だけで 1 段先まで決まる local_step を、全部の場合で確かめて使う
  4. だから(4 節)
       odd_blocks           同じ色のかたまりは、どの段でも奇数の長さ
       no_wall              白・黒・黒・白の壁は、どの段にも現れない
  5. 黒の背景に白 1 マスを置いて始めた規則 73 は、黒 1 マスから始めた規則 109 の白黒反転(5 節)
       white73              規則 109 は 73 の白と黒を入れ替えた規則。規則 109 の模様は v0.9 で証明済み(足す型)

  ■ 確かめ方
       lean tetrahedron.lean
     Lean 4.13.0。外部パッケージなし。10 秒ほど。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     定義の rule、cell、cellW と、上に挙げた定理の文。

  ■ 出典
     rule と cell は v0.9 の oeis_empirical_15.lean と同じ文。
-/

namespace Tetra

def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-! ## 1. 正四面体 -/

/-- 規則 150 は、黒の数が奇数の 4 つの角で黒。規則 105 は、偶数の 4 つの角で黒。 -/
theorem tetra150 : ∀ l c r : Bool, rule 150 l c r = (l ^^ c ^^ r) := by decide
theorem tetra105 : ∀ l c r : Bool, rule 105 l c r = !(l ^^ c ^^ r) := by decide

/-- 4 つの角は、どの 2 つも 2 か所だけ違う(正四面体)。 -/
def dist (a b : Nat) : Nat := (List.range 3).countP (fun i => a.testBit i != b.testBit i)
theorem regular : (∀ a ∈ [1, 2, 4, 7], ∀ b ∈ [1, 2, 4, 7], a ≠ b → dist a b = 2) ∧
    (∀ a ∈ [0, 3, 5, 6], ∀ b ∈ [0, 3, 5, 6], a ≠ b → dist a b = 2) := by decide

/-- 角を 1 つ、左向きの辺に沿ってずらす(真ん中と右が同じ 2 つの角の、白黒を入れ替える)。 -/
def slideL (R : Nat) (c r : Bool) (l' c' r' : Bool) : Bool :=
  bif (c' == c && r' == r) then !rule R l' c' r' else rule R l' c' r'
/-- 右向きの辺に沿ってずらす。 -/
def slideR (R : Nat) (l c : Bool) (l' c' r' : Bool) : Bool :=
  bif (l' == l && c' == c) then !rule R l' c' r' else rule R l' c' r'

theorem slide30  : ∀ l c r : Bool, rule 30  l c r = slideL 150 true true l c r := by decide
theorem slide135 : ∀ l c r : Bool, rule 135 l c r = slideL 150 false false l c r := by decide
theorem slide86  : ∀ l c r : Bool, rule 86  l c r = slideR 150 true true l c r := by decide
theorem slide149 : ∀ l c r : Bool, rule 149 l c r = slideR 150 false false l c r := by decide
theorem slide45  : ∀ l c r : Bool, rule 45  l c r = slideL 105 true false l c r := by decide
theorem slide75  : ∀ l c r : Bool, rule 75  l c r = slideL 105 false true l c r := by decide
theorem slide101 : ∀ l c r : Bool, rule 101 l c r = slideR 105 false true l c r := by decide
theorem slide89  : ∀ l c r : Bool, rule 89  l c r = slideR 105 true false l c r := by decide

/-- 規則 73 は、規則 105 の正四面体から、黒・白・黒の角を 1 つ削ったもの。 -/
theorem cut73 : ∀ l c r : Bool, rule 73 l c r = (rule 105 l c r && !(l && !c && r)) := by decide

/-! ## 2. 壁 -/

/-- 白・黒・黒・白は、外が何色でも次の段も白・黒・黒・白。 -/
theorem wall_stays (t : Nat) (x : Int)
    (h : cell 73 t (x - 1) = false ∧ cell 73 t x = true ∧ cell 73 t (x + 1) = true ∧
      cell 73 t (x + 2) = false) :
    cell 73 (t + 1) (x - 1) = false ∧ cell 73 (t + 1) x = true ∧ cell 73 (t + 1) (x + 1) = true ∧
      cell 73 (t + 1) (x + 2) = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : x - 1 + 1 = x := by omega
  have e2 : x + 1 - 1 = x := by omega
  have e3 : x + 2 - 1 = x + 1 := by omega
  have e4 : x + 1 + 1 = x + 2 := by omega
  simp only [cell]
  rw [e1, e2, e3, e4, h1, h2, h3, h4]
  have k1 : ∀ a : Bool, rule 73 a false true = false := by decide
  have k2 : ∀ a : Bool, rule 73 true false a = false := by decide
  exact ⟨k1 _, by decide, by decide, k2 _⟩

/-- 規則 105 では、壁の左隣の白(□)は、その左が黒(■)なら黒に変わる。だから □■■□ は壁にならない。 -/
theorem wall105 : rule 105 true false true = true := by decide

/-- 同じ壁は、そのあといつまでも残る。 -/
theorem wall_forever (t : Nat) (x : Int)
    (h : cell 73 t (x - 1) = false ∧ cell 73 t x = true ∧ cell 73 t (x + 1) = true ∧
      cell 73 t (x + 2) = false) : ∀ n : Nat,
    cell 73 (t + n) (x - 1) = false ∧ cell 73 (t + n) x = true ∧ cell 73 (t + n) (x + 1) = true ∧
      cell 73 (t + n) (x + 2) = false
  | 0 => h
  | n + 1 => wall_stays (t + n) x (wall_forever t x h n)

/-! ## 3. 色が変わる所 -/

/-- 段 t で、色が変わる所 p(p - 1 と p で色が違う)では、p が偶数なら黒、奇数なら白。 -/
def Inv (t : Nat) : Prop :=
  ∀ p : Int, cell 73 t (p - 1) ≠ cell 73 t p → cell 73 t p = decide (p % 2 = 0)

theorem inv0 : Inv 0 := by
  intro p h
  simp only [cell] at h ⊢
  by_cases hp : p = 0
  · subst hp; decide
  · by_cases hq : p = 1
    · subst hq; decide
    · have hp1 : ¬ p - 1 = 0 := by omega
      simp [hp, hp1] at h

/-- 4 マスの中だけで決まる一歩。e は「p が偶数か」。 -/
theorem local_step : ∀ a b c d e : Bool,
    (a ≠ b → b = !e) → (b ≠ c → c = e) → (c ≠ d → d = !e) →
    rule 73 a b c ≠ rule 73 b c d → rule 73 b c d = e := by decide

theorem even_prev (p : Int) : decide ((p - 1) % 2 = 0) = !decide (p % 2 = 0) := by
  by_cases h : p % 2 = 0
  · have : ¬ (p - 1) % 2 = 0 := by omega
    simp [h, this]
  · have : (p - 1) % 2 = 0 := by omega
    simp [h, this]

theorem even_next (p : Int) : decide ((p + 1) % 2 = 0) = !decide (p % 2 = 0) := by
  by_cases h : p % 2 = 0
  · have : ¬ (p + 1) % 2 = 0 := by omega
    simp [h, this]
  · have : (p + 1) % 2 = 0 := by omega
    simp [h, this]

theorem inv_succ (t : Nat) (h : Inv t) : Inv (t + 1) := by
  intro p hp
  have e1 : p - 1 - 1 = p - 2 := by omega
  have e2 : p - 1 + 1 = p := by omega
  have e3 : p + 1 - 1 = p := by omega
  simp only [cell] at hp ⊢
  rw [e1, e2] at hp
  have ha := h (p - 1)
  have hb := h p
  have hc := h (p + 1)
  rw [e1, even_prev] at ha
  rw [e3, even_next] at hc
  exact local_step _ _ _ _ _ ha hb hc hp

/-- 黒 1 マスから始めた規則 73 では、どの段でも、色が変わる所は偶数番目なら黒、奇数番目なら白。 -/
theorem inv : ∀ t : Nat, Inv t
  | 0 => inv0
  | t + 1 => inv_succ t (inv t)

/-! ## 4. かたまりは奇数の長さ、壁はできない -/

/-- マス x から y までが同じ色のかたまりで、両隣が違う色なら、長さ y - x + 1 は奇数。 -/
theorem odd_blocks (t : Nat) (x y : Int) (hxy : x ≤ y)
    (hx : cell 73 t (x - 1) ≠ cell 73 t x) (hy : cell 73 t y ≠ cell 73 t (y + 1))
    (hin : ∀ z : Int, x ≤ z → z ≤ y → cell 73 t z = cell 73 t x) :
    (y - x + 1) % 2 = 1 := by
  have h1 := inv t x hx
  have h2 := inv t (y + 1) (by rw [show y + 1 - 1 = y by omega]; exact hy)
  have h3 := hin y hxy (Int.le_refl y)
  rw [h3, h1, h2] at hy
  by_cases a : x % 2 = 0 <;> by_cases b : (y + 1) % 2 = 0
  · exact absurd (by simp [a, b]) hy
  · omega
  · omega
  · exact absurd (by simp [a, b]) hy

/-- 白・黒・黒・白の壁は、黒 1 マスから始めた規則 73 には、どの段にも現れない。 -/
theorem no_wall (t : Nat) (x : Int) :
    ¬ (cell 73 t (x - 1) = false ∧ cell 73 t x = true ∧ cell 73 t (x + 1) = true ∧
      cell 73 t (x + 2) = false) := by
  rintro ⟨h1, h2, h3, h4⟩
  have a := inv t x (by rw [h1, h2]; decide)
  have b := inv t (x + 2) (by rw [show x + 2 - 1 = x + 1 by omega, h3, h4]; decide)
  rw [h2] at a
  rw [h4] at b
  have ha : x % 2 = 0 := of_decide_eq_true a.symm
  have hb : ¬ (x + 2) % 2 = 0 := of_decide_eq_false b.symm
  omega

/-! ## 5. 白 1 マスから始めた規則 73 -/

/-- 黒の背景に白 1 マスを置いて始めた模様。 -/
def cellW (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x ≠ 0)
  | t + 1, x => rule R (cellW R t (x - 1)) (cellW R t x) (cellW R t (x + 1))

/-- 規則 109 は、規則 73 の白と黒を入れ替えた規則。 -/
theorem swap73 : ∀ l c r : Bool, rule 73 l c r = !rule 109 (!l) (!c) (!r) := by decide

/-- 黒の背景に白 1 マスを置いて始めた規則 73 は、黒 1 マスから始めた規則 109 の白黒反転。 -/
theorem white73 : ∀ (t : Nat) (x : Int), cellW 73 t x = !cell 109 t x
  | 0, x => by
    simp only [cellW, cell]
    by_cases h : x = 0 <;> simp [h]
  | t + 1, x => by
    simp only [cellW, cell]
    rw [white73 t (x - 1), white73 t x, white73 t (x + 1), swap73]
    simp only [Bool.not_not]

end Tetra

#print axioms Tetra.regular
#print axioms Tetra.slide30
#print axioms Tetra.cut73
#print axioms Tetra.wall_forever
#print axioms Tetra.wall105
#print axioms Tetra.inv
#print axioms Tetra.odd_blocks
#print axioms Tetra.no_wall
#print axioms Tetra.white73
