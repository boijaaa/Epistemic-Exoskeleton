/-
  v0.9 で型が見つからなかった 37 規則のうち 28 規則は、どの段のどのマスの色も言い当てられる

  ■ 証明していること(黒 1 マスから始めた模様について)
  1. 24 規則は入れ子になっている(13 節)
       18 22 26 60 82 90 102 105 126 129 146 150 153 154 161 165 167 169 181 182 195 210 218 225
       nested_color   段と横の位置を 1 桁ずつ読んで表をたどると、そのマスの色になる
       nested_shapes  どれだけ縮めて見ても、表にある形しか出てこない
  2. 規則 110、124、137、193 は、3100 段目から先、どのマスも前の段の写しになっている(14 節)
       settled        240 段前、213 段前、32 段前のどのマスの写しかを、位置だけで決める式
       copies_both    そのため、両端とも、no_walk_8.lean と同じ意味の写しの型になる(15 節)

  ■ 確かめ方
       lean remaining_28.lean
     Lean 4.13.0。外部パッケージなし。1 分ほど。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1 節と 2 節の定義と、13〜15 節の定理の文。途中の証明は Lean が確かめる。

  ■ 出典
     規則の番号の付け方は Wolfram による。1 節の定義は v0.9 の oeis_empirical_15.lean と同じ文。
-/

import Lean

namespace Remaining

/-! ## 1. 定義 -/

/-- Wolfram の番号付け。左・中・右の 3 マスを 2 進数と見て、規則番号のその桁を次の状態にする。 -/
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが ON。 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-! ## 2. 形の表と、その読み方 -/

/-- 表の 1 行。1 つの形について、
    next  1 段階縮めたとき、どの番号の形に移るか。段の桁が i、横の桁が j なら 2 * i + j 番目
    neg   いちばん上の段の、すぐ左のマス(横 -1)の色
    pos   いちばん上の段の、始めのマス(横 0)の色 -/
structure Row where
  next : List Nat
  neg : Bool
  pos : Bool

abbrev Table := List Row

def Table.row (A : Table) (s : Nat) : Row := A.getD s ⟨[], false, false⟩

/-- 形 s から、桁 (i, j) を 1 つ読んで移る先。 -/
def Table.go (A : Table) (s i j : Nat) : Nat := (A.row s).next.getD (2 * i + j) s

/-- 段 t を p 進数、横 y を 2 進数で書き、下の桁から k 桁を 1 桁ずつ読む。
    読むたびに形を移り、読み終えた形の色を答える。 -/
def read (p : Nat) (A : Table) : Nat → Nat → Nat → Int → Bool
  | 0, s, _, y => bif decide (y < 0) then (A.row s).neg else (A.row s).pos
  | k + 1, s, t, y => read p A k (A.go s (t % p) (y % 2).toNat) (t / p) (y / 2)

/-- 1 つの規則の見方と表。
    steps  何段ごとに飛ばして見るか(横はいつも 2 マスごと)
    slide  見る枠を 1 段ごとに何マス動かすか。横の位置 y は、マス y + slide * t を指す -/
structure Zoom where
  rule : Nat
  steps : Nat
  slide : Int
  table : Table

/-! ## 3. 計算の道具 -/

/-- n を先に計算してから f に渡す。値は f n と同じ。 -/
def force {α : Type} (n : Nat) (f : Nat → α) : α := match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl

/-- 計算の確認を、Lean の核にだけ任せる。公理は増えない。新しい版の `decide +kernel` にあたる。 -/
elab "by_kernel" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainGoal
  goal.assign (Lean.mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Bool) (Lean.mkConst ``true))

/-- 調べ終えた番号の覚え書き。 -/
inductive Tree
  | nil
  | node (l : Tree) (v : Nat) (r : Tree)

/-- 覚え書きに c があるか。(計算を速くするため、再帰を rec で直接書く) -/
noncomputable def Tree.has (c : Nat) (T : Tree) : Bool :=
  T.rec false fun _ v _ l r => bif Nat.blt c v then l else bif Nat.blt v c then r else true

/-- 覚え書きに c を足す。 -/
noncomputable def Tree.add (c : Nat) (T : Tree) : Tree :=
  T.rec (node nil c nil) fun l v r l' r' =>
    bif Nat.blt c v then node l' v r else bif Nat.blt v c then node l v r' else node l v r

theorem Tree.has_nil (c : Nat) : has c nil = false := rfl

theorem Tree.has_node (c v : Nat) (l r : Tree) :
    has c (node l v r) = if c < v then has c l else if v < c then has c r else true := by
  show (bif Nat.blt c v then has c l else bif Nat.blt v c then has c r else true) = _
  simp only [cond_eq_if, Nat.blt_eq]

theorem Tree.add_node (c v : Nat) (l r : Tree) :
    add c (node l v r) = if c < v then node (add c l) v r else if v < c then node l v (add c r) else node l v r := by
  show (bif Nat.blt c v then node (add c l) v r else bif Nat.blt v c then node l v (add c r) else node l v r) = _
  simp only [cond_eq_if, Nat.blt_eq]

theorem Tree.has_add (c d : Nat) (T : Tree) (h : (T.add c).has d = true) : d = c ∨ T.has d = true := by
  induction T with
  | nil =>
    change has d (node nil c nil) = true at h
    rw [has_node] at h
    split at h
    · simp [has_nil] at h
    · split at h
      · simp [has_nil] at h
      · left; omega
  | node l v r ihl ihr =>
    rw [add_node] at h
    rw [has_node]
    split at h
    · rw [has_node] at h
      split at h
      · rename_i h2; rw [if_pos h2]; exact ihl h
      · rename_i h2; rw [if_neg h2]; exact Or.inr h
    · split at h
      · rw [has_node] at h
        split at h
        · rename_i h2; rw [if_pos h2]; exact Or.inr h
        · rename_i h2; rw [if_neg h2]
          split at h
          · rename_i h3; rw [if_pos h3]; exact ihr h
          · rename_i h3; rw [if_neg h3]; exact Or.inr rfl
      · right; rw [has_node] at h; exact h

/-- todo から始めて、行き着く番号を全部たどる。どこでも good なら true。n は打ち切りの回数。 -/
noncomputable def explore (good : Nat → Bool) (next : Nat → List Nat) : Nat → List Nat → Tree → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | n + 1, c :: todo, seen => force c fun c =>
    bif seen.has c then explore good next n todo seen
    else good c && explore good next n (next c ++ todo) (seen.add c)

theorem explore_ok (good : Nat → Bool) (next : Nat → List Nat) :
    ∀ (n : Nat) (todo : List Nat) (seen : Tree), explore good next n todo seen = true →
      ∃ S : Nat → Prop, (∀ c, c ∈ todo → S c ∨ seen.has c = true) ∧
        ∀ c, S c → good c = true ∧ ∀ d, d ∈ next c → S d ∨ seen.has d = true
  | 0, _, _, h => by simp [explore] at h
  | _ + 1, [], _, _ => ⟨fun _ => False, by simp, fun _ h => h.elim⟩
  | n + 1, c :: todo, seen, h => by
    simp only [explore, force_eq] at h
    cases hc : seen.has c with
    | true =>
      rw [hc, cond_true] at h
      obtain ⟨S, h1, h2⟩ := explore_ok good next n todo seen h
      refine ⟨S, fun d hd => ?_, h2⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inr hc
      · exact h1 d hd
    | false =>
      rw [hc, cond_false, Bool.and_eq_true] at h
      obtain ⟨S, h1, h2⟩ := explore_ok good next n _ _ h.2
      have up : ∀ d, S d ∨ (seen.add c).has d = true → (d = c ∨ S d) ∨ seen.has d = true := by
        intro d hd
        rcases hd with hd | hd
        · exact Or.inl (Or.inr hd)
        · rcases Tree.has_add c d seen hd with hd | hd
          · exact Or.inl (Or.inl hd)
          · exact Or.inr hd
      refine ⟨fun d => d = c ∨ S d, fun d hd => ?_, fun d hd => ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact Or.inl (Or.inl rfl)
        · exact up d (h1 d (List.mem_append_right _ hd))
      · rcases hd with rfl | hd
        · exact ⟨h.1, fun e he => up e (h1 e (List.mem_append_left _ he))⟩
        · exact ⟨(h2 d hd).1, fun e he => up e ((h2 d hd).2 e he)⟩

/-- 始めの番号から行き着く所の全体。閉じていて、どこでも good。 -/
theorem explore_closed (good : Nat → Bool) (next : Nat → List Nat) (n c : Nat)
    (h : explore good next n [c] .nil = true) :
    ∃ S : Nat → Prop, S c ∧ ∀ d, S d → good d = true ∧ ∀ e, e ∈ next d → S e := by
  obtain ⟨S, h1, h2⟩ := explore_ok good next n _ _ h
  refine ⟨S, ?_, fun d hd => ⟨(h2 d hd).1, fun e he => ?_⟩⟩
  · rcases h1 c (List.mem_cons_self _ _) with h | h
    · exact h
    · simp [Tree.has_nil] at h
  · rcases (h2 d hd).2 e he with h | h
    · exact h
    · simp [Tree.has_nil] at h

/-! ## 4. 桁を余分に読んでも、答えは変わらない -/

/-- 表の番号がはみ出していないこと。読み終えた形で桁 0 を読み足しても、色が変わらないこと。 -/
def tidy (p : Nat) (A : Table) : Bool :=
  Nat.ble A.length 32 &&
  ((A.all fun r => Nat.beq r.next.length (2 * p) && r.next.all fun n => Nat.blt n A.length) &&
  (List.range A.length).all fun s =>
    (A.row (A.go s 0 0)).pos == (A.row s).pos && (A.row (A.go s 0 1)).neg == (A.row s).neg)

theorem row_far (A : Table) (s : Nat) (h : A.length ≤ s) : A.row s = ⟨[], false, false⟩ := by
  simp only [Table.row, List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem row_mem (A : Table) (s : Nat) (h : s < A.length) : A.row s ∈ A := by
  simp only [Table.row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem go_far (A : Table) (s i j : Nat) (h : A.length ≤ s) : A.go s i j = s := by
  simp only [Table.go, row_far A s h, List.getD_nil]

theorem go_lt {p : Nat} {A : Table} (h : tidy p A = true) (s i j : Nat) (hs : s < A.length)
    (hi : i < p) (hj : j < 2) : A.go s i j < A.length := by
  simp only [tidy, Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.2.1 _ (row_mem A s hs)
  simp only [Bool.and_eq_true, Nat.beq_eq] at h1
  have hl : 2 * i + j < (A.row s).next.length := by rw [h1.1]; omega
  have h2 := List.all_eq_true.mp h1.2 _ (List.getElem_mem hl)
  simp only [Nat.blt_eq] at h2
  simpa only [Table.go, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] using h2

theorem go_lt32 {p : Nat} {A : Table} (h : tidy p A = true) (s i j : Nat) (hs : s < 32)
    (hi : i < p) (hj : j < 2) : A.go s i j < 32 := by
  by_cases hl : s < A.length
  · have h1 := go_lt h s i j hl hi hj
    simp only [tidy, Bool.and_eq_true] at h
    have := Nat.le_of_ble_eq_true h.1
    omega
  · rw [go_far A s i j (by omega)]; exact hs

theorem still {p : Nat} {A : Table} (h : tidy p A = true) (s : Nat) :
    (A.row (A.go s 0 0)).pos = (A.row s).pos ∧ (A.row (A.go s 0 1)).neg = (A.row s).neg := by
  by_cases hl : s < A.length
  · simp only [tidy, Bool.and_eq_true] at h
    have := List.all_eq_true.mp h.2.2 s (List.mem_range.mpr hl)
    simpa only [Bool.and_eq_true, beq_iff_eq] using this
  · rw [go_far A s 0 0 (by omega), go_far A s 0 1 (by omega)]; exact ⟨rfl, rfl⟩

theorem two_pow (k : Nat) : (2 : Int) ^ (k + 1) = 2 * 2 ^ k ∧ (1 : Int) ≤ 2 ^ k := by
  induction k with
  | zero => exact ⟨rfl, by decide⟩
  | succ k ih => rw [Int.pow_succ]; omega

theorem two_pow_le (k n : Nat) : (2 : Int) ^ k ≤ 2 ^ (k + n) := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have := two_pow (k + n)
    rw [← Nat.add_assoc]; omega

theorem read_more {p : Nat} {A : Table} (h : tidy p A = true) (k s t : Nat) (y : Int)
    (ht : t < p ^ k) (h1 : -2 ^ k ≤ y) (h2 : y < 2 ^ k) : read p A (k + 1) s t y = read p A k s t y := by
  induction k generalizing s t y with
  | zero =>
    have ht0 : t = 0 := by simp only [Nat.pow_zero] at ht; omega
    have hy : y = 0 ∨ y = -1 := by simp only [Int.pow_zero] at h1 h2; omega
    subst ht0
    rcases hy with rfl | rfl
    · simpa [read, Nat.zero_mod] using (still h s).1
    · simpa [read, Nat.zero_mod] using (still h s).2
  | succ k ih =>
    have := two_pow k
    have ht' : t / p < p ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at ht; exact ht)
    show read p A (k + 1) _ _ _ = read p A k _ _ _
    exact ih _ _ _ ht' (by omega) (by omega)

theorem read_far {p : Nat} {A : Table} (h : tidy p A = true) (hp : 0 < p) (n k s t : Nat) (y : Int)
    (ht : t < p ^ k) (h1 : -2 ^ k ≤ y) (h2 : y < 2 ^ k) : read p A (k + n) s t y = read p A k s t y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e1 : p ^ k ≤ p ^ (k + n) := Nat.pow_le_pow_right hp (by omega)
    have e2 := two_pow_le k n
    rw [← Nat.add_assoc, read_more h (k + n) s t y (by omega) (by omega) (by omega), ih]

/-! ## 5. 隣り合うマスを一緒に読む

次の段のマスと、その上の 3 マスを一緒に読む。4 マスの形の組は有限個しかないので、
始めの組から行き着く組を全部調べれば、全部の段で規則どおりだと分かる。 -/

/-- 1 マスの印。形 s を、段は a (0 か 1)、横は b (0〜3) だけずらして読む。 -/
def item (s a b : Nat) : Nat := 8 * s + 4 * a + b

def look (p : Nat) (A : Table) (k e t : Nat) (y : Int) : Bool :=
  read p A k (e / 8) (t + e / 4 % 2) (y + ((e % 4 : Nat) : Int))

/-- 桁 (i, j) を読んだ後の印。繰り上がりは次の桁へ送る。 -/
def move (p : Nat) (A : Table) (i j e : Nat) : Nat :=
  item (A.go (e / 8) ((i + e / 4 % 2) % p) ((j + e % 4) % 2)) ((i + e / 4 % 2) / p) ((j + e % 4) / 2)

theorem look_move {p : Nat} (A : Table) (hp : 0 < p) (k e i j t : Nat) (y : Int) (hi : i < p) (hj : j < 2) :
    look p A (k + 1) e (p * t + i) (2 * y + j) = look p A k (move p A i j e) t y := by
  have ha : (i + e / 4 % 2) / p < 2 := Nat.div_lt_of_lt_mul (by omega)
  have e1 : (p * t + i + e / 4 % 2) % p = (i + e / 4 % 2) % p := by rw [Nat.add_assoc, Nat.mul_add_mod]
  have e2 : (p * t + i + e / 4 % 2) / p = t + (i + e / 4 % 2) / p := by rw [Nat.add_assoc, Nat.mul_add_div hp]
  have e3 : ((2 * y + j + ((e % 4 : Nat) : Int)) % 2).toNat = (j + e % 4) % 2 := by omega
  have e4 : (2 * y + j + ((e % 4 : Nat) : Int)) / 2 = y + (((j + e % 4) / 2 : Nat) : Int) := by omega
  simp only [look, read, move, e1, e2, e3, e4]
  generalize A.go (e / 8) ((i + e / 4 % 2) % p) ((j + e % 4) % 2) = s
  generalize (i + e / 4 % 2) / p = a at ha
  have hb : (j + e % 4) / 2 < 4 := by omega
  generalize (j + e % 4) / 2 = b at hb
  have d1 : item s a b / 8 = s := by simp only [item]; omega
  have d2 : item s a b / 4 % 2 = a := by simp only [item]; omega
  have d3 : item s a b % 4 = b := by simp only [item]; omega
  rw [d1, d2, d3]

theorem move_lt {p : Nat} {A : Table} (h : tidy p A = true) (i j e : Nat) (hi : i < p) (hj : j < 2)
    (he : e < 256) : move p A i j e < 256 := by
  have h1 := go_lt32 h (e / 8) ((i + e / 4 % 2) % p) ((j + e % 4) % 2) (by omega) (Nat.mod_lt _ (by omega)) (by omega)
  have ha : (i + e / 4 % 2) / p < 2 := Nat.div_lt_of_lt_mul (by omega)
  simp only [move, item]
  omega

/-- 4 つの印を 1 つの数にまとめる。 -/
def quad (w x y z : Nat) : Nat := ((w * 256 + x) * 256 + y) * 256 + z

theorem quad_ok (w x y z : Nat) (hx : x < 256) (hy : y < 256) (hz : z < 256) :
    quad w x y z / 16777216 = w ∧ quad w x y z / 65536 % 256 = x ∧ quad w x y z / 256 % 256 = y ∧
      quad w x y z % 256 = z := by
  simp only [quad]; omega

/-- 組 c を 4 つの印に戻してから使う。 -/
def split {α : Type} (c : Nat) (f : Nat → Nat → Nat → Nat → α) : α :=
  force (c / 16777216) fun w => force (c / 65536 % 256) fun x =>
    force (c / 256 % 256) fun y => force (c % 256) fun z => f w x y z

theorem split_eq {α : Type} (c : Nat) (f : Nat → Nat → Nat → Nat → α) :
    split c f = f (c / 16777216) (c / 65536 % 256) (c / 256 % 256) (c % 256) := by
  simp only [split, force_eq]

/-- 印 w のマスが、印 x、y、z の 3 マスから規則どおりに決まっているか。 -/
def fits (R p : Nat) (A : Table) (k w x y z t : Nat) (v : Int) : Bool :=
  look p A k w t v == rule R (look p A k x t v) (look p A k y t v) (look p A k z t v)

def fitsGood (R p : Nat) (A : Table) (c : Nat) : Bool :=
  split c fun w x y z => fits R p A 2 w x y z 0 0 && fits R p A 2 w x y z 0 (-1)

def fitsNext (p : Nat) (A : Table) (c : Nat) : List Nat :=
  split c fun w x y z => (List.range (2 * p)).map fun n =>
    quad (move p A (n / 2) (n % 2) w) (move p A (n / 2) (n % 2) x) (move p A (n / 2) (n % 2) y)
      (move p A (n / 2) (n % 2) z)

theorem fits_ok {R p : Nat} {A : Table} (h : tidy p A = true) (hp : 0 < p) (S : Nat → Prop)
    (hS : ∀ c, S c → fitsGood R p A c = true ∧ ∀ d, d ∈ fitsNext p A c → S d) (k c t : Nat) (v : Int)
    (hc : S c) (ht : t < p ^ k) (h1 : -2 ^ k ≤ v) (h2 : v < 2 ^ k) :
    fits R p A (k + 2) (c / 16777216) (c / 65536 % 256) (c / 256 % 256) (c % 256) t v = true := by
  induction k generalizing c t v with
  | zero =>
    have ht0 : t = 0 := by simp only [Nat.pow_zero] at ht; omega
    have hv : v = 0 ∨ v = -1 := by simp only [Int.pow_zero] at h1 h2; omega
    have hg := (hS c hc).1
    simp only [fitsGood, split_eq, Bool.and_eq_true] at hg
    subst ht0
    rcases hv with rfl | rfl
    · exact hg.1
    · exact hg.2
  | succ k ih =>
    have hi : t % p < p := Nat.mod_lt _ hp
    have hj : (v % 2).toNat < 2 := by omega
    have ht' : t / p < p ^ k := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at ht; exact ht)
    have := two_pow k
    have hd := (hS c hc).2
    simp only [fitsNext, split_eq] at hd
    have hd := hd _ (List.mem_map.mpr ⟨2 * (t % p) + (v % 2).toNat, List.mem_range.mpr (by omega), rfl⟩)
    have n1 : (2 * (t % p) + (v % 2).toNat) / 2 = t % p := by omega
    have n2 : (2 * (t % p) + (v % 2).toNat) % 2 = (v % 2).toNat := by omega
    rw [n1, n2] at hd
    have ih := ih _ (t / p) (v / 2) hd ht' (by omega) (by omega)
    have et : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
    have ev : v = 2 * (v / 2) + ((v % 2).toNat : Int) := by omega
    have q := quad_ok (move p A (t % p) (v % 2).toNat (c / 16777216)) _ _ _
      (move_lt h (t % p) (v % 2).toNat (c / 65536 % 256) hi hj (Nat.mod_lt _ (by decide)))
      (move_lt h (t % p) (v % 2).toNat (c / 256 % 256) hi hj (Nat.mod_lt _ (by decide)))
      (move_lt h (t % p) (v % 2).toNat (c % 256) hi hj (Nat.mod_lt _ (by decide)))
    rw [q.1, q.2.1, q.2.2.1, q.2.2.2] at ih
    have m : ∀ x, look p A (k + 1 + 2) x t v = look p A (k + 2) (move p A (t % p) (v % 2).toNat x) (t / p) (v / 2) := by
      intro x
      have := look_move A hp (k + 2) x (t % p) (v % 2).toNat (t / p) (v / 2) hi hj
      rw [← et, ← ev] at this
      exact this
    simp only [fits, m]
    exact ih

/-! ## 6. 0 段目は黒 1 マス -/

def firstGood (A : Table) (c : Nat) : Bool :=
  (A.row (c / 2)).neg == false && (A.row (c / 2)).pos == Nat.beq (c % 2) 1

def firstNext (A : Table) (c : Nat) : List Nat := [2 * A.go (c / 2) 0 0 + c % 2, 2 * A.go (c / 2) 0 1]

theorem first_ok {p : Nat} {A : Table} (S : Nat → Prop)
    (hS : ∀ c, S c → firstGood A c = true ∧ ∀ d, d ∈ firstNext A c → S d) (k c : Nat) (y : Int)
    (hc : S c) (h1 : -2 ^ k ≤ y) (h2 : y < 2 ^ k) :
    read p A k (c / 2) 0 y = (Nat.beq (c % 2) 1 && decide (y = 0)) := by
  induction k generalizing c y with
  | zero =>
    have hy : y = 0 ∨ y = -1 := by simp only [Int.pow_zero] at h1 h2; omega
    have hg := (hS c hc).1
    simp only [firstGood, Bool.and_eq_true, beq_iff_eq] at hg
    rcases hy with rfl | rfl
    · simp [read, hg.2]
    · simp [read, hg.1]
  | succ k ih =>
    have := two_pow k
    have hd := (hS c hc).2
    simp only [read, Nat.zero_mod, Nat.zero_div]
    rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with hy | hy
    · have := ih _ (y / 2) (hd _ (by simp [firstNext] : 2 * A.go (c / 2) 0 0 + c % 2 ∈ firstNext A c)) (by omega) (by omega)
      rw [show (2 * A.go (c / 2) 0 0 + c % 2) / 2 = A.go (c / 2) 0 0 by omega,
        show (2 * A.go (c / 2) 0 0 + c % 2) % 2 = c % 2 by omega] at this
      rw [hy]
      show read p A k (A.go (c / 2) 0 0) 0 (y / 2) = _
      rw [this]
      congr 1
      exact decide_eq_decide.mpr (by omega)
    · have := ih _ (y / 2) (hd _ (by simp [firstNext] : 2 * A.go (c / 2) 0 1 ∈ firstNext A c)) (by omega) (by omega)
      rw [show 2 * A.go (c / 2) 0 1 / 2 = A.go (c / 2) 0 1 by omega,
        show 2 * A.go (c / 2) 0 1 % 2 = 0 by omega] at this
      rw [hy]
      show read p A k (A.go (c / 2) 0 1) 0 (y / 2) = _
      rw [this]
      have : ¬ y = 0 := by omega
      simp [this]

/-! ## 7. 表のとおりに読むと、どの段のどのマスの色も当たる -/

/-- 隣の 3 マスから見た、次の段のマスの位置。枠が右へ動くなら 0、止まっていれば 1、左へ動くなら 2。 -/
def lag (c : Int) : Nat := (1 - c).toNat

/-- 表が正しいことの検査。通れば、全部の段で正しい(次の定理)。 -/
noncomputable def check : Zoom → Bool
  | ⟨R, p, c, A⟩ =>
    Nat.ble 2 p && ((decide (c = 0) || (decide (c = 1) || decide (c = -1))) &&
    (tidy p A &&
    (explore (firstGood A) (firstNext A) 1000 [1] .nil &&
    explore (fitsGood R p A) (fitsNext p A) 10000
      [quad (item 0 1 (lag c)) (item 0 0 0) (item 0 0 1) (item 0 0 2)] .nil)))

theorem read_color (z : Zoom) (h : check z = true) (t : Nat) : ∀ (k : Nat) (y : Int),
    t < z.steps ^ k → -2 ^ k ≤ y → y < 2 ^ k →
      cell z.rule t (y + z.slide * t) = read z.steps z.table k 0 t y := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp2, hc, ht, hf, hr⟩ := h
  have hp : 2 ≤ z.steps := Nat.le_of_ble_eq_true hp2
  obtain ⟨S1, s1, c1⟩ := explore_closed _ _ _ _ hf
  obtain ⟨S2, s2, c2⟩ := explore_closed _ _ _ _ hr
  induction t with
  | zero =>
    intro k y _ h1 h2
    have := first_ok (p := z.steps) S1 c1 k 1 y s1 h1 h2
    show decide (y + z.slide * ((0 : Nat) : Int) = 0) = _
    rw [show (1 : Nat) / 2 = 0 from rfl] at this
    rw [this]
    simp
  | succ t ih =>
    intro k y hk h1 h2
    have e0 := two_pow k
    have e1 : (2 : Int) ^ (k + 2) = 4 * 2 ^ k := by
      rw [(two_pow (k + 1)).1, (two_pow k).1]; omega
    have e2 : (2 : Int) ^ (k + 4) = 16 * 2 ^ k := by
      rw [(two_pow (k + 3)).1, (two_pow (k + 2)).1, e1]; omega
    have p1 : z.steps ^ k ≤ z.steps ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have p2 : z.steps ^ (k + 2) ≤ z.steps ^ (k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← read_far ht (by omega) 4 k 0 (t + 1) y hk h1 h2]
    have key : ∀ l : Nat, l ≤ 2 → lag z.slide = l → (l : Int) = 1 - z.slide →
        cell z.rule (t + 1) (y + z.slide * ((t + 1 : Nat) : Int)) = read z.steps z.table (k + 4) 0 (t + 1) y := by
      intro l hl hlag hls
      have f := fits_ok ht (by omega) S2 c2 (k + 2) _ t (y - l) s2 (by omega) (by omega) (by omega)
      have q := quad_ok (item 0 1 (lag z.slide)) (item 0 0 0) (item 0 0 1) (item 0 0 2)
        (by decide) (by decide) (by decide)
      rw [q.1, q.2.1, q.2.2.1, q.2.2.2] at f
      simp only [fits, beq_iff_eq] at f
      have L : ∀ a b : Nat, a < 2 → b < 4 → ∀ y' : Int,
          look z.steps z.table (k + 2 + 2) (item 0 a b) t y' = read z.steps z.table (k + 4) 0 (t + a) (y' + b) := by
        intro a b ha hb y'
        have d1 : item 0 a b / 8 = 0 := by simp only [item]; omega
        have d2 : item 0 a b / 4 % 2 = a := by simp only [item]; omega
        have d3 : item 0 a b % 4 = b := by simp only [item]; omega
        simp only [look, d1, d2, d3]
      rw [L 1 _ (by omega) (by omega), L 0 0 (by omega) (by omega), L 0 1 (by omega) (by omega),
        L 0 2 (by omega) (by omega), hlag] at f
      rw [show y - (l : Int) + (l : Int) = y by omega] at f
      rw [f]
      have i0 := ih (k + 4) (y - l + ((0 : Nat) : Int)) (by omega) (by omega) (by omega)
      have i1 := ih (k + 4) (y - l + ((1 : Nat) : Int)) (by omega) (by omega) (by omega)
      have i2 := ih (k + 4) (y - l + ((2 : Nat) : Int)) (by omega) (by omega) (by omega)
      simp only [Nat.add_zero]
      rw [← i0, ← i1, ← i2]
      simp only [cell]
      have m : z.slide * ((t + 1 : Nat) : Int) = z.slide * (t : Int) + z.slide := by
        rw [Int.ofNat_add, Int.mul_add]; simp
      rw [m]
      congr 2 <;> omega
    rcases hc with hc | hc | hc
    · exact key 1 (by omega) (by rw [hc]; rfl) (by rw [hc]; rfl)
    · exact key 0 (by omega) (by rw [hc]; rfl) (by rw [hc]; rfl)
    · exact key 2 (by omega) (by rw [hc]; rfl) (by rw [hc]; rfl)

/-! ## 8. どれだけ縮めても、出てくる形は表の中のものだけ -/

theorem read_split {p : Nat} {A : Table} (h : tidy p A = true) (hp : 0 < p) (k : Nat) :
    ∀ (s0 i j : Nat), s0 < A.length → i < p ^ k → j < 2 ^ k →
      ∃ s, s < A.length ∧ ∀ (n t : Nat) (y : Int),
        read p A (n + k) s0 (p ^ k * t + i) (2 ^ k * y + j) = read p A n s t y := by
  induction k with
  | zero =>
    intro s0 i j hs hi hj
    refine ⟨s0, hs, fun n t y => ?_⟩
    have hi : i = 0 := by simpa using hi
    have hj : j = 0 := by simpa using hj
    subst hi hj
    simp
  | succ k ih =>
    intro s0 i j hs hi hj
    rw [Nat.pow_succ] at hi hj
    have hi' : i / p < p ^ k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    obtain ⟨s, hs', H⟩ := ih (A.go s0 (i % p) (j % 2)) (i / p) (j / 2)
      (go_lt h _ _ _ hs (Nat.mod_lt _ hp) (by omega)) hi' (by omega)
    refine ⟨s, hs', fun n t y => ?_⟩
    rw [← H n t y, ← Nat.add_assoc]
    simp only [read]
    have a1 : p ^ (k + 1) * t + i = p * (p ^ k * t) + i := by
      rw [Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    have b1 : (2 : Int) ^ (k + 1) * y + j = 2 * (2 ^ k * y) + j := by
      rw [(two_pow k).1, Int.mul_assoc]
    rw [a1, b1, Nat.mul_add_mod, Nat.mul_add_div hp]
    generalize (2 : Int) ^ k * y = Y
    rw [show ((2 * Y + (j : Int)) % 2).toNat = j % 2 by omega,
      show (2 * Y + (j : Int)) / 2 = Y + ((j / 2 : Nat) : Int) by omega]

theorem two_pow_cast (k : Nat) : ((2 ^ k : Nat) : Int) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [(two_pow k).1, ← ih, Nat.pow_succ]; omega

theorem two_pow_mul (k n : Nat) (y : Int) (h1 : -2 ^ n ≤ y) (h2 : y < 2 ^ n) :
    -2 ^ (n + k) ≤ (2 : Int) ^ k * y ∧ (2 : Int) ^ k * y + 2 ^ k ≤ 2 ^ (n + k) := by
  induction k with
  | zero => simp only [Int.pow_zero, Int.one_mul, Nat.add_zero]; omega
  | succ k ih =>
    rw [← Nat.add_assoc, (two_pow k).1, (two_pow (n + k)).1, Int.mul_assoc]
    omega

theorem read_shapes (z : Zoom) (h : check z = true) (k i j : Nat) (hi : i < z.steps ^ k) (hj : j < 2 ^ k) :
    ∃ s, s < z.table.length ∧ ∀ (n t : Nat) (y : Int), t < z.steps ^ n → -2 ^ n ≤ y → y < 2 ^ n →
      cell z.rule (z.steps ^ k * t + i) (2 ^ k * y + j + z.slide * ((z.steps ^ k * t + i : Nat) : Int)) =
        read z.steps z.table n s t y := by
  have h0 := h
  simp only [check, Bool.and_eq_true] at h0
  obtain ⟨hp2, _, ht, hf, _⟩ := h0
  have hp : 0 < z.steps := by have := Nat.le_of_ble_eq_true hp2; omega
  have hlen : 0 < z.table.length := by
    obtain ⟨S, s1, c1⟩ := explore_closed _ _ _ _ hf
    have := (c1 _ s1).1
    by_cases hl : 0 < z.table.length
    · exact hl
    · simp [firstGood, row_far z.table (1 / 2) (by omega)] at this
  obtain ⟨s, hs, H⟩ := read_split ht hp k 0 i j hlen hi hj
  refine ⟨s, hs, fun n t y h1 h2 h3 => ?_⟩
  rw [← H n t y]
  apply read_color z h
  · have : z.steps ^ k * t + i < z.steps ^ k * (t + 1) := by rw [Nat.mul_succ]; omega
    have h4 : z.steps ^ k * (t + 1) ≤ z.steps ^ k * z.steps ^ n := Nat.mul_le_mul_left _ h1
    rw [Nat.pow_add, Nat.mul_comm (z.steps ^ n)]
    omega
  · have := two_pow_mul k n y h2 h3
    omega
  · have := two_pow_mul k n y h2 h3
    have := two_pow_cast k
    omega

/-! ## 9. 規則 110 の行を、1 つの数で持つ -/

/-- 規則 110 の模様は、右へは伸びない。 -/
theorem cell_right (t : Nat) (x : Int) (h : 0 < x) : cell 110 t x = false := by
  induction t generalizing x with
  | zero => simp only [cell, decide_eq_false_iff_not]; omega
  | succ t ih =>
    simp only [cell, ih x h, ih (x + 1) (by omega)]
    cases cell 110 t (x - 1) <;> decide

/-- 規則 110 の 1 段。行を 2 進数として読んだ数 w から、次の行の数を作る。
    自分か右が黒で、左も含めた 3 つとも黒ではないところが黒になる。 -/
def step (w : Nat) : Nat := (w ||| w <<< 1) ^^^ (w >>> 1 &&& (w &&& w <<< 1))

/-- t 段目の行を 2 進数として読んだ数。1, 3, 7, 13, 31, … -/
def rowAt : Nat → Nat
  | 0 => 1
  | t + 1 => step (rowAt t)

/-- 下から i 桁目が、右端から i マス目の色になっている。 -/
theorem row_ok (t i : Nat) : (rowAt t).testBit i = cell 110 t (-(i : Int)) := by
  induction t generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow]
    exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    have hr : (rowAt t <<< 1).testBit i = cell 110 t (-(i : Int) + 1) := by
      rw [Nat.testBit_shiftLeft]
      cases i with
      | zero => rw [cell_right t _ (by omega)]; rfl
      | succ i =>
        rw [Nat.add_sub_cancel, ih i, show -((i + 1 : Nat) : Int) + 1 = -(i : Int) by omega]
        simp
    have hl : (rowAt t >>> 1).testBit i = cell 110 t (-(i : Int) - 1) := by
      rw [Nat.testBit_shiftRight, ih (1 + i), show -((1 + i : Nat) : Int) = -(i : Int) - 1 by omega]
    simp only [rowAt, step, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, hl, hr, ih i, cell]
    cases cell 110 t (-(i : Int) - 1) <;> cases cell 110 t (-(i : Int)) <;>
      cases cell 110 t (-(i : Int) + 1) <;> decide

def run : Nat → Nat → Nat
  | 0, w => w
  | n + 1, w => force (step w) (run n)

theorem run_ok (n t : Nat) : run n (rowAt t) = rowAt (t + n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [run, force_eq]
    rw [show t + (n + 1) = t + 1 + n by omega]
    exact ih (t + 1)

/-! ## 10. 規則 110 は、3100 段目から先、前の段の写しだけでできている -/

/-- 段 t のマスが、3 つの範囲でそれぞれ前の段の写しになっている。3 つの範囲は重なっている。 -/
structure Copies (t : Nat) : Prop where
  right : ∀ x : Int, 13370 ≤ 71 * x + 6 * t → cell 110 t x = cell 110 (t - 240) x
  front : ∀ x : Int, 265 ≤ x + t → x ≤ -20 → cell 110 t x = cell 110 (t - 213) (x + 18)
  left : ∀ x : Int, 71 * x + 6 * t ≤ 8561 → cell 110 t x = cell 110 (t - 32) (x + 32)

/-- u と v が、下から lo 桁目以上、hi 桁目未満で同じか。 -/
def agree (u v lo hi : Nat) : Bool := Nat.beq (((u ^^^ v) % 2 ^ hi) >>> lo) 0

theorem agree_ok {u v lo hi : Nat} (h : agree u v lo hi = true) (i : Nat) (h1 : lo ≤ i) (h2 : i < hi) :
    u.testBit i = v.testBit i := by
  have h := Nat.eq_of_beq_eq_true h
  have h3 : ((((u ^^^ v) % 2 ^ hi) >>> lo).testBit (i - lo)) = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_xor, show lo + (i - lo) = i by omega,
    decide_eq_true h2, Bool.true_and] at h3
  revert h3
  cases u.testBit i <;> cases v.testBit i <;> decide

/-- 上の桁が全部同じか。 -/
def agreeUp (u v lo : Nat) : Bool := Nat.beq ((u ^^^ v) >>> lo) 0

theorem agreeUp_ok {u v lo : Nat} (h : agreeUp u v lo = true) (i : Nat) (h1 : lo ≤ i) :
    u.testBit i = v.testBit i := by
  have h := Nat.eq_of_beq_eq_true h
  have h3 : (((u ^^^ v) >>> lo).testBit (i - lo)) = false := by rw [h, Nat.zero_testBit]
  rw [Nat.testBit_shiftRight, Nat.testBit_xor, show lo + (i - lo) = i by omega] at h3
  revert h3
  cases u.testBit i <;> cases v.testBit i <;> decide

/-- 段 t の行 r を、240 段前の行 a、213 段前の行 b、32 段前の行 c と見比べる。 -/
def same (t r a b c : Nat) : Bool :=
  agree r a 0 ((6 * t - 13370) / 71 + 1) &&
  (agree r (b <<< 18) 20 (t - 264) && agreeUp r (c <<< 32) ((6 * t - 8561 + 70) / 71))

theorem same_ok (t : Nat) (h1 : 3100 ≤ t)
    (h : same t (rowAt t) (rowAt (t - 240)) (rowAt (t - 213)) (rowAt (t - 32)) = true) : Copies t := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨ha, hb, hc⟩ := h
  have pos : ∀ x : Int, x ≤ 0 → -(((-x).toNat : Nat) : Int) = x := by omega
  constructor
  · intro x hx
    by_cases h0 : x ≤ 0
    · have := agree_ok ha (-x).toNat (by omega) (by omega)
      rwa [row_ok, row_ok, pos x h0] at this
    · rw [cell_right t x (by omega), cell_right (t - 240) x (by omega)]
  · intro x hx h20
    have := agree_ok hb (-x).toNat (by omega) (by omega)
    rw [Nat.testBit_shiftLeft, row_ok, row_ok, pos x (by omega),
      show -(((-x).toNat - 18 : Nat) : Int) = x + 18 by omega,
      decide_eq_true (show (-x).toNat ≥ 18 by omega), Bool.true_and] at this
    exact this
  · intro x hx
    have := agreeUp_ok hc (-x).toNat (by omega)
    rw [Nat.testBit_shiftLeft, row_ok, row_ok, pos x (by omega),
      show -(((-x).toNat - 32 : Nat) : Int) = x + 32 by omega,
      decide_eq_true (show (-x).toNat ≥ 32 by omega), Bool.true_and] at this
    exact this

/-- 4 本の行を一緒に n 段進めながら、毎段見比べる。 -/
def follow : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, t, r, a, b, c =>
    same t r a b c &&
      force (step r) fun r => force (step a) fun a => force (step b) fun b => force (step c) fun c =>
        follow n (t + 1) r a b c

theorem follow_ok (n t : Nat) (ht : 240 ≤ t)
    (h : follow n t (rowAt t) (rowAt (t - 240)) (rowAt (t - 213)) (rowAt (t - 32)) = true) (i : Nat) (hi : i < n) :
    same (t + i) (rowAt (t + i)) (rowAt (t + i - 240)) (rowAt (t + i - 213)) (rowAt (t + i - 32)) = true := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    simp only [follow, force_eq, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      have ih := ih (t + 1) (by omega)
      rw [show t + 1 - 240 = t - 240 + 1 by omega, show t + 1 - 213 = t - 213 + 1 by omega,
        show t + 1 - 32 = t - 32 + 1 by omega] at ih
      rw [show t + (i + 1) = t + 1 + i by omega]
      exact ih h.2 i (by omega)

/-- 0 段目から計算して、3100 段目から 240 段ぶんを見比べる。 -/
def start110 : Bool :=
  force (run 2860 (rowAt 0)) fun a => force (run 27 a) fun b => force (run 181 b) fun c =>
    force (run 32 c) fun r => follow 240 3100 r a b c

theorem base (h : start110 = true) (t : Nat) (h1 : 3100 ≤ t) (h2 : t < 3340) : Copies t := by
  simp only [start110, force_eq, run_ok] at h
  have := follow_ok 240 3100 (by omega) h (t - 3100) (by omega)
  rw [show 3100 + (t - 3100) = t by omega] at this
  exact same_ok t h1 this

/-- 3 マスから次の色が決まるので、3 マスとも写しなら、次の段も写しになる。 -/
theorem next_same {t t' : Nat} {x x' : Int} (h1 : cell 110 t (x - 1) = cell 110 t' (x' - 1))
    (h2 : cell 110 t x = cell 110 t' x') (h3 : cell 110 t (x + 1) = cell 110 t' (x' + 1)) :
    cell 110 (t + 1) x = cell 110 (t' + 1) x' := by
  simp only [cell, h1, h2, h3]

/-- 帰納法の本体。範囲の端のマスは、隣の範囲の写しを使って確かめる。 -/
theorem copies (h : start110 = true) (t : Nat) : 3100 ≤ t → Copies t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases hb : t < 3340
    · exact base h t ht hb
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have P := ih u (by omega) (by omega)
      have Q1 := ih (u + 1 - 240) (by omega) (by omega)
      have Q2 := ih (u + 1 - 213) (by omega) (by omega)
      have Q3 := ih (u + 1 - 32) (by omega) (by omega)
      -- 範囲の内側は、すぐ上の 3 マスから
      have R : ∀ x : Int, 13370 ≤ 71 * (x - 1) + 6 * u → cell 110 (u + 1) x = cell 110 (u + 1 - 240) x := by
        intro x hx
        have := next_same (P.right (x - 1) (by omega)) (P.right x (by omega)) (P.right (x + 1) (by omega))
        rwa [show u - 240 + 1 = u + 1 - 240 by omega] at this
      have F : ∀ x : Int, 265 ≤ x - 1 + u → x + 1 ≤ -20 → cell 110 (u + 1) x = cell 110 (u + 1 - 213) (x + 18) := by
        intro x hx hx'
        have a := P.front (x - 1) (by omega) (by omega)
        have c := P.front (x + 1) (by omega) (by omega)
        rw [show x - 1 + 18 = x + 18 - 1 by omega] at a
        rw [show x + 1 + 18 = x + 18 + 1 by omega] at c
        have := next_same a (P.front x (by omega) (by omega)) c
        rwa [show u - 213 + 1 = u + 1 - 213 by omega] at this
      have L : ∀ x : Int, 71 * (x + 1) + 6 * u ≤ 8561 → cell 110 (u + 1) x = cell 110 (u + 1 - 32) (x + 32) := by
        intro x hx
        have a := P.left (x - 1) (by omega)
        have c := P.left (x + 1) (by omega)
        rw [show x - 1 + 32 = x + 32 - 1 by omega] at a
        rw [show x + 1 + 32 = x + 32 + 1 by omega] at c
        have := next_same a (P.left x (by omega)) c
        rwa [show u - 32 + 1 = u + 1 - 32 by omega] at this
      have e1 : u + 1 - 240 - 213 = u + 1 - 213 - 240 := by omega
      have e2 : u + 1 - 32 - 213 = u + 1 - 213 - 32 := by omega
      constructor
      · intro x hx
        by_cases hi : 13370 ≤ 71 * (x - 1) + 6 * (u : Int)
        · exact R x hi
        · rw [F x (by omega) (by omega), Q2.right (x + 18) (by omega), Q1.front x (by omega) (by omega), e1]
      · intro x hx hx'
        by_cases hi : 265 ≤ x - 1 + (u : Int)
        · by_cases hj : x + 1 ≤ -20
          · exact F x hi hj
          · rw [R x (by omega), Q1.front x (by omega) (by omega), Q2.right (x + 18) (by omega), e1]
        · rw [L x (by omega), Q3.front (x + 32) (by omega) (by omega), Q2.left (x + 18) (by omega), e2,
            show x + 32 + 18 = x + 18 + 32 by omega]
      · intro x hx
        by_cases hi : 71 * (x + 1) + 6 * (u : Int) ≤ 8561
        · exact L x hi
        · rw [F x (by omega) (by omega), Q2.left (x + 18) (by omega), Q3.front (x + 32) (by omega) (by omega), e2,
            show x + 32 + 18 = x + 18 + 32 by omega]

/-! ## 11. 残りの 3 規則は、規則 110 の裏返しと白黒反転 -/

/-- 左右を入れ替えた規則は、左右を入れ替えた模様になる。 -/
theorem mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) (x : Int) :
    cell R' t x = cell R t (-x) := by
  induction t generalizing x with
  | zero => exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    simp only [cell, h, ih]
    rw [show -(x - 1) = -x + 1 by omega, show -(x + 1) = -x - 1 by omega]

/-- 規則 137 の模様は、規則 110 の白黒を反転して、1 段と 1 マスずらしたもの。 -/
theorem negative (t : Nat) (x : Int) : cell 137 (t + 1) x = !cell 110 (t + 2) (x - 1) := by
  induction t generalizing x with
  | zero =>
    have near : x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ (x < -1 ∨ 3 < x) := by omega
    rcases near with rfl | rfl | rfl | rfl | rfl | far
    · decide
    · decide
    · decide
    · decide
    · decide
    · have e : ∀ (R : Nat) (y : Int), y ≠ 0 → cell R 0 y = false := fun _ _ hy => decide_eq_false hy
      have a : ∀ y : Int, y < -1 ∨ 1 < y → cell 110 1 y = false := by
        intro y hy
        show rule 110 (cell 110 0 (y - 1)) (cell 110 0 y) (cell 110 0 (y + 1)) = false
        rw [e _ _ (by omega), e _ _ (by omega), e _ _ (by omega)]; decide
      show rule 137 (cell 137 0 (x - 1)) (cell 137 0 x) (cell 137 0 (x + 1)) =
        !rule 110 (cell 110 1 (x - 1 - 1)) (cell 110 1 (x - 1)) (cell 110 1 (x - 1 + 1))
      rw [e _ _ (by omega), e _ _ (by omega), e _ _ (by omega), a _ (by omega), a _ (by omega), a _ (by omega)]
      decide
  | succ t ih =>
    show rule 137 (cell 137 (t + 1) (x - 1)) (cell 137 (t + 1) x) (cell 137 (t + 1) (x + 1)) =
      !rule 110 (cell 110 (t + 2) (x - 1 - 1)) (cell 110 (t + 2) (x - 1)) (cell 110 (t + 2) (x - 1 + 1))
    rw [ih, ih, ih, show x + 1 - 1 = x - 1 + 1 by omega]
    cases cell 110 (t + 2) (x - 1 - 1) <;> cases cell 110 (t + 2) (x - 1) <;>
      cases cell 110 (t + 2) (x - 1 + 1) <;> decide

theorem settled110 (h : start110 = true) (t : Nat) (ht : 3100 ≤ t) (x : Int) :
    cell 110 t x =
      if 13500 ≤ 71 * x + 6 * t then cell 110 (t - 240) x
      else if 71 * x + 6 * t ≤ 8500 then cell 110 (t - 32) (x + 32)
      else cell 110 (t - 213) (x + 18) := by
  have C := copies h t ht
  split
  · exact C.right x (by omega)
  · split
    · exact C.left x (by omega)
    · exact C.front x (by omega) (by omega)

theorem settled137 (h : start110 = true) (t : Nat) (ht : 3100 ≤ t) (x : Int) :
    cell 137 t x =
      if 13500 ≤ 71 * x + 6 * t then cell 137 (t - 240) x
      else if 71 * x + 6 * t ≤ 8500 then cell 137 (t - 32) (x + 32)
      else cell 137 (t - 213) (x + 18) := by
  have C := copies h (t + 1) (by omega)
  have n : ∀ (u : Nat) (y : Int), 1 ≤ u → cell 137 u y = !cell 110 (u + 1) (y - 1) := by
    intro u y hu
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    exact negative v y
  rw [n t x (by omega)]
  split
  · rw [n (t - 240) x (by omega), C.right (x - 1) (by omega), show t + 1 - 240 = t - 240 + 1 by omega]
  · split
    · rw [n (t - 32) (x + 32) (by omega), C.left (x - 1) (by omega), show t + 1 - 32 = t - 32 + 1 by omega,
        show x - 1 + 32 = x + 32 - 1 by omega]
    · rw [n (t - 213) (x + 18) (by omega), C.front (x - 1) (by omega) (by omega),
        show t + 1 - 213 = t - 213 + 1 by omega, show x - 1 + 18 = x + 18 - 1 by omega]

theorem mirror124 (t : Nat) (x : Int) : cell 124 t (-x) = cell 110 t x := by
  rw [mirror (R := 110) (by decide), Int.neg_neg]

theorem mirror193 (t : Nat) (x : Int) : cell 193 t (-x) = cell 137 t x := by
  rw [mirror (R := 137) (by decide), Int.neg_neg]

/-! ## 12. 表の一覧

行の番号は 0 から。0 番が元の模様。search_pictures.py が見つけたもので、正しさは次の check_all で確かめる。 -/

def z18 : Zoom := ⟨18, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z22 : Zoom := ⟨22, 2, 0, [
  ⟨[1, 2, 1, 3], false, true⟩,
  ⟨[1, 2, 2, 3], false, true⟩,
  ⟨[2, 2, 2, 2], false, false⟩,
  ⟨[1, 4, 3, 3], true, true⟩,
  ⟨[2, 4, 3, 2], true, false⟩]⟩

def z26 : Zoom := ⟨26, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z60 : Zoom := ⟨60, 2, 0, [
  ⟨[0, 1, 0, 0], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩]⟩

def z82 : Zoom := ⟨82, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z90 : Zoom := ⟨90, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z102 : Zoom := ⟨102, 2, 0, [
  ⟨[0, 1, 0, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[1, 2, 2, 2], true, false⟩]⟩

def z105 : Zoom := ⟨105, 2, 0, [
  ⟨[1, 2, 3, 4], false, true⟩,
  ⟨[1, 2, 1, 5], false, true⟩,
  ⟨[2, 2, 2, 2], false, false⟩,
  ⟨[3, 6, 3, 4], true, false⟩,
  ⟨[3, 7, 7, 3], false, false⟩,
  ⟨[1, 8, 8, 1], true, true⟩,
  ⟨[6, 6, 6, 6], true, true⟩,
  ⟨[6, 7, 4, 7], false, true⟩,
  ⟨[2, 8, 5, 8], true, false⟩]⟩

def z126 : Zoom := ⟨126, 2, 0, [
  ⟨[1, 2, 0, 3], false, true⟩,
  ⟨[1, 4, 4, 3], false, true⟩,
  ⟨[5, 6, 7, 8], false, false⟩,
  ⟨[1, 9, 3, 3], true, true⟩,
  ⟨[4, 4, 4, 4], false, false⟩,
  ⟨[5, 4, 4, 8], false, false⟩,
  ⟨[4, 6, 7, 4], false, false⟩,
  ⟨[10, 6, 7, 7], false, true⟩,
  ⟨[5, 11, 8, 8], true, false⟩,
  ⟨[4, 9, 3, 4], true, false⟩,
  ⟨[10, 4, 4, 7], false, true⟩,
  ⟨[4, 11, 8, 4], true, false⟩]⟩

def z129 : Zoom := ⟨129, 2, 0, [
  ⟨[1, 2, 3, 4], false, true⟩,
  ⟨[1, 5, 6, 4], false, true⟩,
  ⟨[7, 8, 9, 10], false, false⟩,
  ⟨[11, 12, 3, 4], true, false⟩,
  ⟨[11, 13, 4, 4], false, false⟩,
  ⟨[5, 5, 6, 6], false, false⟩,
  ⟨[6, 6, 6, 6], true, true⟩,
  ⟨[7, 5, 6, 10], false, false⟩,
  ⟨[5, 8, 9, 6], false, false⟩,
  ⟨[14, 15, 9, 9], true, false⟩,
  ⟨[16, 17, 10, 10], false, true⟩,
  ⟨[11, 6, 6, 4], true, false⟩,
  ⟨[16, 15, 9, 10], true, true⟩,
  ⟨[6, 13, 4, 6], false, true⟩,
  ⟨[14, 6, 6, 9], true, false⟩,
  ⟨[6, 15, 9, 6], true, true⟩,
  ⟨[16, 6, 6, 10], true, true⟩,
  ⟨[6, 17, 10, 6], false, true⟩]⟩

def z146 : Zoom := ⟨146, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z150 : Zoom := ⟨150, 2, 0, [
  ⟨[0, 1, 0, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 3, 0], true, true⟩,
  ⟨[1, 3, 2, 3], true, false⟩]⟩

def z153 : Zoom := ⟨153, 2, 0, [
  ⟨[0, 1, 2, 3], false, true⟩,
  ⟨[1, 1, 4, 4], false, false⟩,
  ⟨[2, 4, 2, 3], true, false⟩,
  ⟨[4, 3, 3, 3], false, true⟩,
  ⟨[4, 4, 4, 4], true, true⟩]⟩

def z154 : Zoom := ⟨154, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z161 : Zoom := ⟨161, 2, 0, [
  ⟨[1, 2, 3, 4], false, true⟩,
  ⟨[1, 5, 6, 4], false, true⟩,
  ⟨[7, 8, 9, 10], false, false⟩,
  ⟨[11, 12, 3, 4], true, false⟩,
  ⟨[11, 13, 4, 4], false, false⟩,
  ⟨[5, 5, 6, 6], false, false⟩,
  ⟨[6, 6, 6, 6], true, true⟩,
  ⟨[7, 5, 6, 10], false, false⟩,
  ⟨[5, 8, 9, 6], false, false⟩,
  ⟨[14, 15, 9, 9], true, false⟩,
  ⟨[16, 17, 10, 10], false, true⟩,
  ⟨[11, 6, 6, 4], true, false⟩,
  ⟨[16, 15, 9, 10], true, true⟩,
  ⟨[6, 13, 4, 6], false, true⟩,
  ⟨[14, 6, 6, 9], true, false⟩,
  ⟨[6, 15, 9, 6], true, true⟩,
  ⟨[16, 6, 6, 10], true, true⟩,
  ⟨[6, 17, 10, 6], false, true⟩]⟩

def z165 : Zoom := ⟨165, 2, 0, [
  ⟨[0, 1, 2, 3], false, true⟩,
  ⟨[1, 1, 2, 2], false, false⟩,
  ⟨[2, 2, 2, 2], true, true⟩,
  ⟨[4, 5, 3, 3], false, false⟩,
  ⟨[4, 2, 2, 3], true, false⟩,
  ⟨[2, 5, 3, 2], false, true⟩]⟩

def z167 : Zoom := ⟨167, 2, 0, [
  ⟨[1, 2, 3, 4], false, true⟩,
  ⟨[1, 5, 4, 4], false, true⟩,
  ⟨[2, 2, 3, 3], false, false⟩,
  ⟨[3, 3, 3, 3], true, true⟩,
  ⟨[4, 3, 3, 6], true, false⟩,
  ⟨[5, 5, 4, 7], false, false⟩,
  ⟨[4, 7, 6, 6], false, false⟩,
  ⟨[3, 7, 6, 3], false, true⟩]⟩

def z169 : Zoom := ⟨169, 4, -1, [
  ⟨[1, 2, 3, 4, 5, 6, 3, 7], false, true⟩,
  ⟨[8, 9, 10, 11, 12, 13, 10, 14], false, true⟩,
  ⟨[2, 15, 4, 16, 4, 16, 4, 16], false, false⟩,
  ⟨[12, 17, 10, 17, 5, 18, 3, 19], true, false⟩,
  ⟨[4, 16, 4, 16, 4, 16, 4, 16], true, false⟩,
  ⟨[12, 11, 10, 11, 12, 13, 10, 14], true, false⟩,
  ⟨[4, 20, 4, 20, 21, 20, 21, 20], true, false⟩,
  ⟨[4, 20, 6, 20, 21, 20, 7, 22], true, false⟩,
  ⟨[8, 9, 12, 11, 12, 13, 12, 13], false, true⟩,
  ⟨[9, 9, 11, 11, 11, 11, 11, 11], false, false⟩,
  ⟨[12, 17, 12, 17, 5, 18, 5, 18], true, false⟩,
  ⟨[11, 11, 11, 11, 11, 11, 11, 11], true, true⟩,
  ⟨[12, 11, 12, 11, 12, 13, 12, 13], true, false⟩,
  ⟨[11, 17, 11, 17, 23, 17, 23, 17], true, true⟩,
  ⟨[11, 17, 13, 17, 23, 17, 14, 24], true, true⟩,
  ⟨[9, 9, 11, 17, 11, 11, 23, 17], false, false⟩,
  ⟨[11, 11, 11, 17, 11, 11, 23, 17], true, true⟩,
  ⟨[17, 11, 17, 11, 17, 16, 17, 16], true, false⟩,
  ⟨[17, 17, 17, 17, 24, 20, 24, 20], true, false⟩,
  ⟨[17, 17, 18, 17, 24, 20, 19, 22], true, false⟩,
  ⟨[17, 11, 17, 17, 17, 16, 24, 20], true, false⟩,
  ⟨[4, 16, 6, 16, 4, 16, 6, 25], true, false⟩,
  ⟨[17, 11, 18, 17, 17, 16, 19, 22], true, false⟩,
  ⟨[11, 11, 13, 11, 11, 11, 13, 23], true, true⟩,
  ⟨[17, 11, 18, 11, 17, 16, 18, 25], true, false⟩,
  ⟨[11, 11, 13, 17, 11, 11, 14, 24], true, true⟩]⟩

def z181 : Zoom := ⟨181, 2, 0, [
  ⟨[1, 2, 3, 4], false, true⟩,
  ⟨[1, 5, 6, 4], false, true⟩,
  ⟨[2, 2, 3, 3], false, false⟩,
  ⟨[3, 3, 3, 3], true, true⟩,
  ⟨[3, 4, 7, 3], false, true⟩,
  ⟨[5, 5, 6, 4], false, false⟩,
  ⟨[6, 3, 3, 7], true, false⟩,
  ⟨[6, 4, 7, 7], false, false⟩]⟩

def z182 : Zoom := ⟨182, 2, 0, [
  ⟨[1, 2, 0, 3], false, true⟩,
  ⟨[1, 4, 1, 3], false, true⟩,
  ⟨[5, 6, 2, 2], false, false⟩,
  ⟨[1, 7, 3, 3], true, true⟩,
  ⟨[4, 4, 1, 7], false, false⟩,
  ⟨[5, 4, 1, 2], false, false⟩,
  ⟨[4, 6, 2, 7], false, false⟩,
  ⟨[4, 7, 3, 7], true, false⟩]⟩

def z195 : Zoom := ⟨195, 2, 0, [
  ⟨[0, 1, 2, 2], false, true⟩,
  ⟨[1, 1, 3, 3], false, false⟩,
  ⟨[2, 3, 2, 2], true, false⟩,
  ⟨[3, 3, 3, 3], true, true⟩]⟩

def z210 : Zoom := ⟨210, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z218 : Zoom := ⟨218, 2, 0, [
  ⟨[0, 1, 1, 2], false, true⟩,
  ⟨[1, 1, 1, 1], false, false⟩,
  ⟨[0, 3, 2, 2], true, true⟩,
  ⟨[1, 3, 2, 1], true, false⟩]⟩

def z225 : Zoom := ⟨225, 4, 1, [
  ⟨[1, 2, 3, 4, 5, 6, 3, 7], false, true⟩,
  ⟨[8, 9, 10, 11, 12, 13, 10, 14], false, true⟩,
  ⟨[15, 2, 16, 4, 16, 4, 16, 4], false, false⟩,
  ⟨[12, 17, 10, 17, 5, 18, 3, 19], false, false⟩,
  ⟨[16, 4, 16, 4, 16, 4, 16, 4], false, true⟩,
  ⟨[12, 11, 10, 11, 12, 13, 10, 14], true, false⟩,
  ⟨[20, 4, 20, 4, 20, 21, 20, 21], false, true⟩,
  ⟨[20, 4, 20, 6, 20, 21, 22, 7], false, true⟩,
  ⟨[8, 9, 12, 11, 12, 13, 12, 13], false, true⟩,
  ⟨[9, 9, 11, 11, 11, 11, 11, 11], false, false⟩,
  ⟨[12, 17, 12, 17, 5, 18, 5, 18], false, false⟩,
  ⟨[11, 11, 11, 11, 11, 11, 11, 11], true, true⟩,
  ⟨[12, 11, 12, 11, 12, 13, 12, 13], true, false⟩,
  ⟨[17, 11, 17, 11, 17, 23, 17, 23], true, true⟩,
  ⟨[17, 11, 17, 13, 17, 23, 24, 14], true, true⟩,
  ⟨[9, 9, 17, 11, 11, 11, 17, 23], false, false⟩,
  ⟨[11, 11, 17, 11, 11, 11, 17, 23], true, true⟩,
  ⟨[11, 17, 11, 17, 16, 17, 16, 17], false, true⟩,
  ⟨[17, 17, 17, 17, 20, 24, 20, 24], false, true⟩,
  ⟨[17, 17, 17, 18, 20, 24, 22, 19], false, true⟩,
  ⟨[11, 17, 17, 17, 16, 17, 20, 24], false, true⟩,
  ⟨[16, 4, 16, 6, 16, 4, 25, 6], false, true⟩,
  ⟨[11, 17, 17, 18, 16, 17, 22, 19], false, true⟩,
  ⟨[11, 11, 11, 13, 11, 11, 23, 13], true, true⟩,
  ⟨[11, 17, 11, 18, 16, 17, 25, 18], false, true⟩,
  ⟨[11, 11, 17, 13, 11, 11, 24, 14], true, true⟩]⟩

def catalogue : List Zoom := [
  z18, z22, z26, z60, z82, z90, z102, z105,
  z126, z129, z146, z150, z153, z154, z161, z165,
  z167, z169, z181, z182, z195, z210, z218, z225]

theorem catalogue_size : catalogue.length = 24 := by decide

theorem check_all : (catalogue.all check) = true := by by_kernel

theorem check_110 : start110 = true := by by_kernel

/-! ## 13. 結果 1　24 規則は入れ子になっている -/

/-- 段 t とマス y + slide * t の色は、t と y を k 桁読んだ答えになる。
    k は、t と y が k 桁に収まれば何でもよい。だから、どの段のどのマスにも使える。 -/
theorem nested_color (z : Zoom) (hz : z ∈ catalogue) (k t : Nat) (y : Int)
    (ht : t < z.steps ^ k) (h1 : -2 ^ k ≤ y) (h2 : y < 2 ^ k) :
    cell z.rule t (y + z.slide * t) = read z.steps z.table k 0 t y :=
  read_color z (List.all_eq_true.mp check_all z hz) t k y ht h1 h2

/-- 模様を steps^k 段ごと、2^k マスごとに飛ばして見る。どこから見始めても(i と j)、
    出てくるのは、表の形のどれか 1 つ(s)と同じ模様になる。k をどれだけ大きくしても、形の種類は増えない。 -/
theorem nested_shapes (z : Zoom) (hz : z ∈ catalogue) (k i j : Nat) (hi : i < z.steps ^ k) (hj : j < 2 ^ k) :
    ∃ s, s < z.table.length ∧ ∀ (n t : Nat) (y : Int), t < z.steps ^ n → -2 ^ n ≤ y → y < 2 ^ n →
      cell z.rule (z.steps ^ k * t + i) (2 ^ k * y + j + z.slide * ((z.steps ^ k * t + i : Nat) : Int)) =
        read z.steps z.table n s t y :=
  read_shapes z (List.all_eq_true.mp check_all z hz) k i j hi hj

/-! ## 14. 結果 2　規則 110 の仲間は、3100 段目から先、前の段の写しになる -/

/-- s は模様が伸びる向き。規則 110 と 137 は左へ、124 と 193 は右へ伸びる。
    右の 3 つの式はどれも t より前の段なので、3100 段目より前の行だけで、その先が全部決まる。 -/
theorem settled (R : Nat) (s : Int) (h : (R, s) ∈ [(110, 1), (137, 1), (124, -1), (193, -1)])
    (t : Nat) (ht : 3100 ≤ t) (x : Int) :
    cell R t (s * x) =
      if 13500 ≤ 71 * x + 6 * t then cell R (t - 240) (s * x)
      else if 71 * x + 6 * t ≤ 8500 then cell R (t - 32) (s * (x + 32))
      else cell R (t - 213) (s * (x + 18)) := by
  have neg : ∀ y : Int, -1 * y = -y := by intro y; omega
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [Int.one_mul] using settled110 check_110 t ht x
  · simpa only [Int.one_mul] using settled137 check_110 t ht x
  · simpa only [neg, mirror124] using settled110 check_110 t ht x
  · simpa only [neg, mirror193] using settled137 check_110 t ht x

/-! ## 15. 写しの型を、斜めの列の言葉で言い直す -/

/-- 写しの型(右端)。右端から z₀ マスより内側のどの斜めの列も、十分先の段では、a 段前の b マス右の写しになる。
    no_walk_8.lean と同じ文。 -/
def CopiesRight (R : Nat) : Prop :=
  ∃ (a : Nat) (b : Int) (z₀ : Nat), 0 < a ∧ ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t : Nat, t₁ ≤ t →
    cell R (t + a) (((t + a : Nat) : Int) - z) = cell R t (((t + a : Nat) : Int) - z + b)

/-- 写しの型(左端)。左端から z₀ マスより内側のどの斜めの列も、十分先の段では、a 段前の b マス左の写しになる。
    no_walk_8.lean と同じ文。 -/
def CopiesLeft (R : Nat) : Prop :=
  ∃ (a : Nat) (b : Int) (z₀ : Nat), 0 < a ∧ ∀ z : Nat, z₀ ≤ z → ∃ t₁ : Nat, ∀ t : Nat, t₁ ≤ t →
    cell R (t + a) ((z : Int) - ((t + a : Nat) : Int)) = cell R t ((z : Int) - ((t + a : Nat) : Int) - b)

/-- 規則 110 の仲間は、両端とも、この意味で写しの型になる。 -/
theorem copies_both (R : Nat) (hR : R ∈ [110, 137, 124, 193]) : CopiesRight R ∧ CopiesLeft R := by
  have hR' : (R, (1 : Int)) ∈ [(110, 1), (137, 1), (124, -1), (193, -1)] ∨
      (R, (-1 : Int)) ∈ [(110, 1), (137, 1), (124, -1), (193, -1)] := by
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> decide
  rcases hR' with h | h
  · -- 左へ伸びる 110 と 137。右端は 240 段前の同じマス、左端は 32 段前の 32 マス右。
    refine ⟨⟨240, 0, 0, by decide, fun z _ => ⟨13500 + 71 * z, fun t ht => ?_⟩⟩,
      ⟨32, -32, 0, by decide, fun z _ => ⟨3100 + 71 * z, fun t ht => ?_⟩⟩⟩
    · have := settled R 1 h (t + 240) (by omega) (((t + 240 : Nat) : Int) - z)
      rw [if_pos (by omega), Int.one_mul, show t + 240 - 240 = t by omega] at this
      rw [Int.add_zero]; exact this
    · have := settled R 1 h (t + 32) (by omega) ((z : Int) - ((t + 32 : Nat) : Int))
      rw [if_neg (by omega), if_pos (by omega), Int.one_mul, Int.one_mul, show t + 32 - 32 = t by omega] at this
      rw [show (z : Int) - ((t + 32 : Nat) : Int) - -32 = (z : Int) - ((t + 32 : Nat) : Int) + 32 by omega]
      exact this
  · -- 右へ伸びる 124 と 193。左右が入れ替わる。
    refine ⟨⟨32, -32, 0, by decide, fun z _ => ⟨3100 + 71 * z, fun t ht => ?_⟩⟩,
      ⟨240, 0, 0, by decide, fun z _ => ⟨13500 + 71 * z, fun t ht => ?_⟩⟩⟩
    · have := settled R (-1) h (t + 32) (by omega) ((z : Int) - ((t + 32 : Nat) : Int))
      rw [if_neg (by omega), if_pos (by omega), show t + 32 - 32 = t by omega] at this
      rw [show ((t + 32 : Nat) : Int) - z = -1 * ((z : Int) - ((t + 32 : Nat) : Int)) by omega,
        show -1 * ((z : Int) - ((t + 32 : Nat) : Int)) + -32 = -1 * ((z : Int) - ((t + 32 : Nat) : Int) + 32) by omega]
      exact this
    · have := settled R (-1) h (t + 240) (by omega) (((t + 240 : Nat) : Int) - z)
      rw [if_pos (by omega), show t + 240 - 240 = t by omega] at this
      rw [show (z : Int) - ((t + 240 : Nat) : Int) = -1 * (((t + 240 : Nat) : Int) - z) by omega,
        show -1 * (((t + 240 : Nat) : Int) - z) - 0 = -1 * (((t + 240 : Nat) : Int) - z) by omega]
      exact this

/-! ## 16. 例　規則 150 の、10 の 100 乗より 1 つ手前の段。中央から右へ 6 マス -/

set_option exponentiation.threshold 1000 in
example : (List.range 6).map (fun x => cell 150 (10 ^ 100 - 1) (x : Nat)) = [true, false, true, true, false, true] := by
  have mem : z150 ∈ catalogue := by
    unfold catalogue
    repeat first | exact List.mem_cons_self _ _ | apply List.mem_cons_of_mem
  have h : ∀ x : Nat, x < 6 → cell 150 (10 ^ 100 - 1) x = read 2 z150.table 333 0 (10 ^ 100 - 1) x := by
    intro x hx
    have := nested_color z150 mem 333 (10 ^ 100 - 1) x (by decide) (by omega) (by omega)
    rwa [show z150.slide = 0 from rfl, Int.zero_mul, Int.add_zero] at this
  rw [List.map_congr_left (fun x hx => h x (List.mem_range.mp hx))]
  have : ((List.range 6).map fun x => read 2 z150.table 333 0 (10 ^ 100 - 1) (x : Nat)) ==
    [true, false, true, true, false, true] := by by_kernel
  exact eq_of_beq this

/-! ## 17. 使った公理の一覧　sorryAx が出なければ、証明に穴はない -/

#print axioms nested_color
#print axioms nested_shapes
#print axioms settled
#print axioms copies_both

end Remaining
