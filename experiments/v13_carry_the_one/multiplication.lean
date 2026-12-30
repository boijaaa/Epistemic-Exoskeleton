/-
  かけ算の例題1問で、筆算が全部決まるには何桁要るか

  ■ 約束(one_example.lean と同じ)
     学ぶ人は、右端の桁から同じ規則で1桁ずつ進むことと、次の桁へ渡す記憶が j 種類で、始めは 0 だということを知っている。
     どの記憶でどの数字を見たら、何を書いて何を渡すのかは知らない。それを例題1問だけから決める。

  ■ 証明していること
  1. with_working   10進の ×2 から ×9 まで、途中式つきなら 10j 桁より短い例題では足りず、
                    ちょうど 10j 桁で足りる例題がある
  2. answer_only    3進から10進まで、1桁の数をかける36種類の全部で、答えだけで足りる最短の桁数。
                    10進なら ×2 から順に 30、45、60、75、91、106、122、138 桁。
                    これより短い例題では足りず、ちょうどこの桁数で足りる例題がある
  3. times_lower_even、times_lower_odd
                    b進の ×j(2 ≦ j ≦ b)で、これより短いと足りない、という限りの式
  4. even_namings   記憶の種類が偶数のとき、グループが多すぎると、名前の付け方の数は偶数になる
                    (always_even.md の定理)
  5. times_correct  ここで定義した筆算が、本当のかけ算になっていること

  ■ 証明していないこと
     3 の式の桁数で足りる例題が、11進から先の ×3 以上にもいつもあるかどうかと、最短の例題の数。
     ×2 は、何進でも最短がちょうど 3b 桁になることを、one_example.lean の doubling_both で証明した。

  ■ 確かめ方
       lean multiplication.lean
     Lean 4.13.0。外部パッケージなし。1分半ほど。
     エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1節の定義、8節の Groups、free、namings、Valid の定義と even_namings の文、14節の answerDigits、15節の定理の文。
-/

namespace Multiplication

/-! ## 1 定義 -/

/-- 1桁ずつ読む筆算。`S` は記憶(かけ算なら繰り上がり)、`Q` は1桁の問題、`D` は答えの1桁 -/
structure Machine (S Q D : Type) where
  next : S → Q → S
  out  : S → Q → D

section
variable {S Q D : Type}

/-- 問題を読み終えたときの記憶 -/
def run (M : Machine S Q D) : S → List Q → S
  | s, [] => s
  | s, p :: w => run M (M.next s p) w

/-- 答え。読んだ順に並べる(右端の桁から) -/
def answer (M : Machine S Q D) : S → List Q → List D
  | _, [] => []
  | s, p :: w => M.out s p :: answer M (M.next s p) w

/-- 途中式。各桁が次の桁へ渡す記憶。最後の桁の外へ出る分も含む -/
def working (M : Machine S Q D) : S → List Q → List S
  | _, [] => []
  | s, p :: w => M.next s p :: working M (M.next s p) w

/-- 例題 `w` は答えだけ見せれば足りる:
    記憶の種類が同じで、`w` で `A` と同じ答えを出す筆算は、どの問題でも `A` と同じ答えを出す。
    記憶は `s0`(繰り上がりなし)から始める。 -/
def EnoughByAnswer (A : Machine S Q D) (s0 : S) (w : List Q) : Prop :=
  ∀ M : Machine S Q D, answer M s0 w = answer A s0 w → ∀ v, answer M s0 v = answer A s0 v

/-- 例題 `w` を途中式つきで見せれば足りる -/
def EnoughWithWorking (A : Machine S Q D) (s0 : S) (w : List Q) : Prop :=
  ∀ M : Machine S Q D, answer M s0 w = answer A s0 w → working M s0 w = working A s0 w →
    ∀ v, answer M s0 v = answer A s0 v

end

/-- b進の長い数に、1桁の数 `j` をかける筆算。1桁の問題は数字1つ、記憶は繰り上がり(0 から j−1) -/
def times (b j : Nat) (hj : 0 < j) (hjb : j ≤ b) : Machine (Fin j) (Fin b) (Fin b) where
  next c d := ⟨(j * d.val + c.val) / b, by
    apply Nat.div_lt_of_lt_mul
    have h1 := Nat.mul_le_mul_left j (Nat.le_sub_one_of_lt d.isLt)
    rw [Nat.mul_sub_one, Nat.mul_comm j b] at h1
    have h2 := Nat.le_mul_of_pos_left j (Nat.lt_of_lt_of_le hj hjb)
    have h3 := c.isLt
    omega⟩
  out c d := ⟨(j * d.val + c.val) % b, Nat.mod_lt _ (by omega)⟩

/-- 並べた数字が表す数。右端の桁から並べる -/
def value {b : Nat} : List (Fin b) → Nat
  | [] => 0
  | d :: w => d.val + b * value w

/-- 例題の長さの最短が `n` であること。`Enough w` は「例題 `w` で足りる」 -/
def Shortest {Q : Type} (Enough : List Q → Prop) (n : Nat) : Prop :=
  (∀ w, Enough w → n ≤ w.length) ∧ ∃ w, w.length = n ∧ Enough w

/-! ## 2 1+1=0 の計算

  名前の付け方の数が偶数かどうかだけを見たいので、1+1=0 とする。`x * x = 0` になる文字も使う。 -/

/-- 足し算とかけ算ができて、1+1=0 になる数の集まり -/
class Ring2 (R : Type) extends Add R, Mul R where
  zero : R
  one : R
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  zero_add : ∀ a : R, zero + a = a
  add_self : ∀ a : R, a + a = zero
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, one * a = a
  mul_add : ∀ a b c : R, a * (b + c) = a * b + a * c

section Ring2
variable {R : Type} [Ring2 R]

instance : OfNat R 0 := ⟨Ring2.zero⟩
instance : OfNat R 1 := ⟨Ring2.one⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨Ring2.add_comm⟩
instance : Std.Associative (α := R) (· + ·) := ⟨Ring2.add_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨Ring2.mul_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨Ring2.mul_assoc⟩

theorem zero_add (a : R) : 0 + a = a := Ring2.zero_add a
theorem add_zero (a : R) : a + 0 = a := by rw [Ring2.add_comm]; exact zero_add a
theorem add_self (a : R) : a + a = 0 := Ring2.add_self a
theorem one_mul (a : R) : 1 * a = a := Ring2.one_mul a
theorem mul_one (a : R) : a * 1 = a := by rw [Ring2.mul_comm]; exact one_mul a
theorem add_mul (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [Ring2.mul_comm, Ring2.mul_add, Ring2.mul_comm c a, Ring2.mul_comm c b]
theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [← add_self (1 : R), Ring2.mul_add, add_self, add_self]
theorem zero_mul (a : R) : 0 * a = 0 := by rw [Ring2.mul_comm]; exact mul_zero a
theorem add_self_left (a b : R) : a + (a + b) = b := by
  rw [← Ring2.add_assoc, add_self, zero_add]

/-- 足した答え -/
def sum : List R → R
  | [] => 0
  | a :: l => a + sum l

/-- かけた答え -/
def prod : List R → R
  | [] => 1
  | a :: l => a * prod l

end Ring2

section Pick
variable {R : Type} [Ring2 R] {α : Type}

/-- 並びから1つ取り出して φ をあて、残りに G をあててかける。取り出し方全部の和 -/
def pick (φ : α → R) : (List α → R) → List α → R
  | _, [] => 0
  | G, f :: fs => φ f * G fs + pick φ (fun r => G (f :: r)) fs

theorem pick_add (φ : α → R) : ∀ (fs : List α) (G H : List α → R),
    pick φ (fun r => G r + H r) fs = pick φ G fs + pick φ H fs := by
  intro fs
  induction fs with
  | nil => intro _ _; simp [pick, zero_add]
  | cons f fs ih =>
    intro G H
    simp only [pick, ih, Ring2.mul_add]
    ac_rfl

theorem pick_mul (φ : α → R) (c : R) : ∀ (fs : List α) (G : List α → R),
    pick φ (fun r => c * G r) fs = c * pick φ G fs := by
  intro fs
  induction fs with
  | nil => intro _; simp [pick, mul_zero]
  | cons f fs ih =>
    intro G
    simp only [pick, ih, Ring2.mul_add]
    ac_rfl

theorem pick_add_left (φ ψ : α → R) : ∀ (fs : List α) (G : List α → R),
    pick (fun f => φ f + ψ f) G fs = pick φ G fs + pick ψ G fs := by
  intro fs
  induction fs with
  | nil => intro _; simp [pick, zero_add]
  | cons f fs ih =>
    intro G
    simp only [pick, ih, add_mul]
    ac_rfl

theorem pick_mul_left (φ : α → R) (c : R) : ∀ (fs : List α) (G : List α → R),
    pick (fun f => c * φ f) G fs = c * pick φ G fs := by
  intro fs
  induction fs with
  | nil => intro _; simp [pick, mul_zero]
  | cons f fs ih =>
    intro G
    simp only [pick, ih, Ring2.mul_add]
    ac_rfl

/-- 2つ取り出す順番は、どちらが先でも同じ -/
theorem pick_comm (φ ψ : α → R) : ∀ (fs : List α) (G : List α → R),
    pick φ (pick ψ G) fs = pick ψ (pick φ G) fs := by
  intro fs
  induction fs with
  | nil => intro G; rfl
  | cons f fs ih =>
    intro G
    simp only [pick, pick_add, pick_mul, ih]
    ac_rfl

/-- 同じ φ で2つ取り出すと、2回ずつ現れて消える -/
theorem pick_pick (φ : α → R) : ∀ (fs : List α) (G : List α → R), pick φ (pick φ G) fs = 0 := by
  intro fs
  induction fs with
  | nil => intro G; rfl
  | cons f fs ih =>
    intro G
    simp only [pick, pick_add, pick_mul, ih, add_zero, add_self]

/-- 取り出し方のどれでも 0 なら、和も 0 -/
theorem pick_eq_zero (φ : α → R) (c : R) : ∀ (fs : List α) (G : List α → R),
    (∀ g rest, g ∈ fs → (∀ r ∈ rest, r ∈ fs) → rest.length + 1 = fs.length → φ g * G rest * c = 0) →
      pick φ G fs * c = 0 := by
  intro fs
  induction fs with
  | nil => intro G _; exact zero_mul c
  | cons f fs ih =>
    intro G h
    simp only [pick, add_mul]
    rw [h f fs (List.mem_cons_self _ _) (fun r hr => List.mem_cons_of_mem _ hr) rfl, zero_add]
    apply ih
    intro g rest hg hr hl
    apply h g (f :: rest) (List.mem_cons_of_mem _ hg)
    · intro r hr'
      rcases List.mem_cons.mp hr' with hr' | hr'
      · subst hr'; exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (hr r hr')
    · simp [hl]

end Pick

/-! ## 3 名前を配る和 -/

section Names
variable {R : Type} [Ring2 R] {V : Type}

/-- 名前全部にわたる和 -/
def P (vs : List V) (f : V → R) : R := sum (vs.map f)

/-- `fs` の1つ1つに、`vs` の名前を重ならないように配る。配り方全部にわたる積の和 -/
def M : List V → List (V → R) → R
  | [], [] => 1
  | [], _ :: _ => 0
  | v :: vs, fs => M vs fs + pick (fun f => f v) (M vs) fs

/-- 1つ目の関数を取り出す式。P が1つ出て、残りの関数は1つか2つ減る -/
theorem M_cons : ∀ (vs : List V) (f : V → R) (fs : List (V → R)),
    M vs (f :: fs) = P vs f * M vs fs + pick (fun g => P vs (fun v => f v * g v)) (M vs) fs := by
  intro vs
  induction vs with
  | nil =>
    intro f fs
    have h : pick (fun g : V → R => P [] (fun v => f v * g v)) (M []) fs * 1 = 0 :=
      pick_eq_zero _ _ _ _ (by intros; simp [P, sum, zero_mul])
    rw [mul_one] at h
    rw [h]
    simp [M, P, sum, zero_mul, add_zero]
  | cons v vs ih =>
    intro f fs
    have h1 : (fun r => M vs (f :: r)) =
        fun r => P vs f * M vs r + pick (fun g => P vs (fun v => f v * g v)) (M vs) r := funext (ih f)
    have h2 : (M (v :: vs) : List (V → R) → R) = fun r => M vs r + pick (fun f => f v) (M vs) r := by
      funext r; rfl
    have h3 : ∀ g : V → R, P (v :: vs) g = g v + P vs g := fun g => rfl
    have h4 : M (v :: vs) (f :: fs) = M vs (f :: fs) + (f v * M vs fs + pick (fun f => f v) (fun r => M vs (f :: r)) fs) := rfl
    rw [h4, h1, ih f fs, h2]
    simp only [h3, pick_add, pick_add_left, pick_mul, pick_mul_left, pick_pick, mul_zero, add_mul, Ring2.mul_add, add_zero, zero_add]
    rw [pick_comm (fun f : V → R => f v)]
    generalize P vs f * M vs fs = a
    generalize pick (fun g => P vs fun v => f v * g v) (M vs) fs = b
    generalize f v * M vs fs = c
    generalize P vs f * pick (fun f => f v) (M vs) fs = d
    generalize pick (fun g => P vs fun v => f v * g v) (pick (fun f => f v) (M vs)) fs = e
    generalize f v * pick (fun f => f v) (M vs) fs = x
    have h5 : a + b + (c + (d + e)) = x + (x + (a + b + (c + (d + e)))) := (add_self_left _ _).symm
    rw [h5]
    ac_rfl

/-- 名前より多くは配れない -/
theorem M_short : ∀ (vs : List V) (fs : List (V → R)), vs.length < fs.length → M vs fs = 0 := by
  intro vs
  induction vs with
  | nil =>
    intro fs h
    cases fs with
    | nil => simp at h
    | cons f fs => rfl
  | cons v vs ih =>
    intro fs h
    simp only [List.length_cons] at h
    simp only [M]
    rw [ih fs (by omega), zero_add, ← mul_one (pick _ _ _)]
    apply pick_eq_zero
    intro g rest _ _ hl
    rw [ih rest (by omega), mul_zero, zero_mul]

/-- 名前 `v` を1つ増やす計算 -/
def add1 (v : V) (G : List (V → R) → R) : List (V → R) → R := fun fs => G fs + pick (fun f => f v) G fs

theorem M_add1 (v : V) (vs : List V) : (M (v :: vs) : List (V → R) → R) = add1 v (M vs) := by
  funext fs; rfl

/-- 同じ名前を2回増やすと、もとに戻る -/
theorem add1_add1 (v : V) (G : List (V → R) → R) : add1 v (add1 v G) = G := by
  funext fs
  show G fs + pick (fun f => f v) G fs + pick (fun f => f v) (fun r => G r + pick (fun f => f v) G r) fs = G fs
  rw [pick_add, pick_pick, add_zero, Ring2.add_assoc, add_self, add_zero]

theorem add1_comm (v u : V) (G : List (V → R) → R) : add1 v (add1 u G) = add1 u (add1 v G) := by
  funext fs
  show G fs + pick (fun f => f u) G fs + pick (fun f => f v) (fun r => G r + pick (fun f => f u) G r) fs =
    G fs + pick (fun f => f v) G fs + pick (fun f => f u) (fun r => G r + pick (fun f => f v) G r) fs
  rw [pick_add, pick_add, pick_comm (fun f : V → R => f v)]
  ac_rfl

/-- 名前をいくつか増やす計算 -/
def adds : List V → (List (V → R) → R) → List (V → R) → R
  | [], G => G
  | v :: vs, G => add1 v (adds vs G)

theorem adds_add1 (v : V) (G : List (V → R) → R) : ∀ vs : List V, adds vs (add1 v G) = add1 v (adds vs G) := by
  intro vs
  induction vs with
  | nil => rfl
  | cons u vs ih => simp only [adds]; rw [ih, add1_comm]

/-- 名前の並びを2つに分ける、分け方全部 -/
def splits : List V → List (List V × List V)
  | [] => [([], [])]
  | v :: vs => (splits vs).map (fun s => (v :: s.1, s.2)) ++ (splits vs).map (fun s => (s.1, v :: s.2))

theorem splits_length : ∀ (vs : List V) (s : List V × List V), s ∈ splits vs → s.1.length + s.2.length = vs.length := by
  intro vs
  induction vs with
  | nil => intro s hs; simp [splits] at hs; subst hs; rfl
  | cons v vs ih =>
    intro s hs
    simp only [splits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · have := ih t ht; simp only [List.length_cons]; omega
    · have := ih t ht; simp only [List.length_cons]; omega

/-- 一部の名前だけに配る和は、全部の名前に配る和に、残りの名前をもう1回ずつ増やしたもの -/
theorem splits_M : ∀ (vs : List V) (s : List V × List V), s ∈ splits vs →
    (M s.1 : List (V → R) → R) = adds s.2 (M vs) := by
  intro vs
  induction vs with
  | nil => intro s hs; simp [splits] at hs; subst hs; rfl
  | cons v vs ih =>
    intro s hs
    simp only [splits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [M_add1, M_add1, ih t ht, adds_add1]
    · simp only [adds]
      rw [M_add1, adds_add1, add1_add1, ih t ht]

theorem sum_append (l m : List R) : sum (l ++ m) = sum l + sum m := by
  induction l with
  | nil => simp [sum, zero_add]
  | cons a l ih =>
    show a + sum (l ++ m) = a + sum l + sum m
    rw [ih, Ring2.add_assoc]

theorem sum_mul_left {α : Type} (c : R) (g : α → R) (l : List α) :
    sum (l.map fun s => c * g s) = c * sum (l.map g) := by
  induction l with
  | nil => simp [sum, mul_zero]
  | cons a l ih => simp only [List.map_cons, sum, ih, Ring2.mul_add]

theorem sum_add {α : Type} (g h : α → R) (l : List α) :
    sum (l.map fun s => g s + h s) = sum (l.map g) + sum (l.map h) := by
  induction l with
  | nil => simp [sum, zero_add]
  | cons a l ih => simp only [List.map_cons, sum, ih]; ac_rfl

theorem sum_eq_zero {α : Type} (g : α → R) (l : List α) (h : ∀ a ∈ l, g a = 0) : sum (l.map g) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, sum]
    rw [h a (List.mem_cons_self _ _), ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), zero_add]

theorem pick_sum {α β : Type} (φ : α → R) (g : β → List α → R) (fs : List α) (l : List β) :
    pick φ (fun r => sum (l.map fun s => g s r)) fs = sum (l.map fun s => pick φ (g s) fs) := by
  induction l with
  | nil =>
    simp only [List.map_nil, sum]
    have := pick_mul φ (0 : R) fs (fun _ => 0)
    simp only [zero_mul] at this
    exact this
  | cons b l ih => simp only [List.map_cons, sum, pick_add, ih]

theorem pick_map {α β : Type} (φ : β → R) (h : α → β) : ∀ (fs : List α) (G : List β → R),
    pick φ G (fs.map h) = pick (fun f => φ (h f)) (fun r => G (r.map h)) fs := by
  intro fs
  induction fs with
  | nil => intro _; rfl
  | cons f fs ih => intro G; simp only [List.map_cons, pick, ih]

/-- `x` をかけた関数たちに名前を配る和を、`x` を使う名前の選び方ごとに分ける -/
theorem M_expand (x : V → R) (hx : ∀ v, x v * x v = 0) : ∀ (vs : List V) (fs : List (V → R)),
    M vs (fs.map fun f v => x v * f v) =
      prod (vs.map fun v => 1 + x v) * sum ((splits vs).map fun s => prod (s.1.map x) * M s.1 fs) := by
  intro vs
  induction vs with
  | nil =>
    intro fs
    cases fs with
    | nil => simp [M, splits, sum, prod, one_mul, add_zero]
    | cons f fs => simp [M, splits, sum, prod, mul_zero, add_zero]
  | cons v vs ih =>
    intro fs
    simp only [M, splits, List.map_append, List.map_map, sum_append, pick_map, List.map_cons, prod]
    rw [ih fs, funext ih]
    simp only [pick_mul, pick_mul_left, pick_sum]
    have h1 : (List.map ((fun s : List V × List V => prod (List.map x s.fst) * M s.fst fs) ∘ fun s => (v :: s.fst, s.snd)) (splits vs)) =
        (splits vs).map fun s => x v * (prod (s.1.map x) * M s.1 fs + prod (s.1.map x) * pick (fun f => f v) (M s.1) fs) := by
      apply List.map_congr_left
      intro s _
      simp only [Function.comp, List.map_cons, prod, M, Ring2.mul_add, Ring2.mul_assoc]
    have h2 : (List.map ((fun s : List V × List V => prod (List.map x s.fst) * M s.fst fs) ∘ fun s => (s.fst, v :: s.snd)) (splits vs)) =
        (splits vs).map fun s => prod (s.1.map x) * M s.1 fs := rfl
    have h7 : ((splits vs).map fun s => prod (s.1.map x) * (x v * pick (fun f => f v) (M s.1) fs)) =
        (splits vs).map fun s => x v * (prod (s.1.map x) * pick (fun f => f v) (M s.1) fs) := by
      apply List.map_congr_left
      intro s _
      ac_rfl
    rw [h1, h2, sum_mul_left, sum_add]
    simp only [h7, sum_mul_left]
    generalize prod (vs.map fun v => 1 + x v) = u
    generalize sum ((splits vs).map fun s => prod (s.1.map x) * M s.1 fs) = y
    generalize sum ((splits vs).map fun s => prod (s.1.map x) * pick (fun f => f v) (M s.1) fs) = d
    have h3 : ∀ a : R, x v * (x v * a) = 0 := by
      intro a; rw [← Ring2.mul_assoc, hx, zero_mul]
    have h4 : (1 + x v) * (x v * (y + d) + y) = y + x v * d := by
      rw [add_mul, one_mul, Ring2.mul_add (x v) (x v * (y + d)) y, h3, zero_add, Ring2.mul_add (x v) y d]
      have h5 : x v * y + x v * d + y + x v * y = x v * y + (x v * y + (y + x v * d)) := by ac_rfl
      rw [h5, add_self_left]
    have h6 : (1 + x v) * u * (x v * (y + d) + y) = u * ((1 + x v) * (x v * (y + d) + y)) := by ac_rfl
    rw [h6, h4, Ring2.mul_add]

/-- `x` を2回かけると 0 になるので、`x` をかけた関数たちの P の積は、名前を重ならないように配る和と同じ -/
theorem prod_P (x : V → R) (hx : ∀ v, x v * x v = 0) (vs : List V) : ∀ fs : List (V → R),
    prod (fs.map fun f => P vs fun v => x v * f v) = M vs (fs.map fun f v => x v * f v) := by
  have hM : M vs ([] : List (V → R)) = 1 := by
    induction vs with
    | nil => rfl
    | cons _ vs ih => simp [M, pick, ih, add_zero]
  intro fs
  induction fs with
  | nil => exact hM.symm
  | cons f fs ih =>
    simp only [List.map_cons, prod]
    rw [M_cons, ih]
    have h : pick (fun g : V → R => P vs fun v => x v * f v * g v) (M vs) (fs.map fun f v => x v * f v) * 1 = 0 := by
      apply pick_eq_zero
      intro g rest hg _ _
      obtain ⟨f', _, rfl⟩ := List.mem_map.mp hg
      have h0 : (P vs fun v => x v * f v * (x v * f' v)) = 0 := by
        apply sum_eq_zero
        intro v _
        have : x v * f v * (x v * f' v) = x v * x v * (f v * f' v) := by ac_rfl
        rw [this, hx, zero_mul]
      rw [h0, zero_mul, zero_mul]
    rw [mul_one] at h
    rw [h, add_zero]

theorem prod_append (l m : List R) : prod (l ++ m) = prod l * prod m := by
  induction l with
  | nil => simp [prod, one_mul]
  | cons a l ih =>
    show a * prod (l ++ m) = a * prod l * prod m
    rw [ih, Ring2.mul_assoc]

/-! ## 4 問題を1つ増やしても、要る個数は名前の数の半分しか増えない(always_even.md の (イ)) -/

section Order
variable (vs : List V) (F : (V → R) → Prop) (N : Nat)

/-- `F` の関数の P を `N` 個以上かけると、必ず 0 になる -/
def Vanish : Prop := ∀ gs : List (V → R), (∀ g ∈ gs, F g) → N ≤ gs.length → prod (gs.map (P vs)) = 0

variable {vs F N}

/-- 名前を配る和は、関数2つにつき、P が1つ以上かかっているのと同じ -/
theorem M_order (hF : ∀ f g, F f → F g → F fun v => f v * g v) (hN : Vanish vs F N) :
    ∀ (n : Nat) (fs gs : List (V → R)), fs.length = n → (∀ f ∈ fs, F f) → (∀ g ∈ gs, F g) →
    2 * N ≤ fs.length + 2 * gs.length → M vs fs * prod (gs.map (P vs)) = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fs gs hn hf hg hl
    cases fs with
    | nil =>
      rw [hN gs hg (by simp at hl; omega), mul_zero]
    | cons f fs =>
      simp only [List.length_cons] at hn hl
      have hf1 : F f := hf f (List.mem_cons_self _ _)
      have hf2 : ∀ g ∈ fs, F g := fun g hg => hf g (List.mem_cons_of_mem _ hg)
      rw [M_cons, add_mul]
      have h1 : P vs f * M vs fs * prod (gs.map (P vs)) = M vs fs * prod ((f :: gs).map (P vs)) := by
        simp only [List.map_cons, prod]; ac_rfl
      rw [h1, ih fs.length (by omega) fs (f :: gs) rfl hf2
        (by intro g hg'; rcases List.mem_cons.mp hg' with h | h
            · rw [h]; exact hf1
            · exact hg g h) (by simp only [List.length_cons]; omega), zero_add]
      apply pick_eq_zero
      intro g rest hg' hr hlr
      have h2 : (P vs fun v => f v * g v) * M vs rest * prod (gs.map (P vs)) =
          M vs rest * prod (((fun v => f v * g v) :: gs).map (P vs)) := by
        simp only [List.map_cons, prod]; ac_rfl
      rw [h2]
      exact ih rest.length (by omega) rest _ rfl (fun r hr' => hf2 r (hr r hr'))
        (by intro g' hg2; rcases List.mem_cons.mp hg2 with h | h
            · rw [h]; exact hF f g hf1 (hf2 g hg')
            · exact hg g' h) (by simp only [List.length_cons]; omega)

/-- 名前を1つ増やすたびに、足りなくなる関数は多くて1つ -/
theorem adds_order (hF : ∀ f g, F f → F g → F fun v => f v * g v) (hN : Vanish vs F N) :
    ∀ (us : List V) (fs gs : List (V → R)), (∀ f ∈ fs, F f) → (∀ g ∈ gs, F g) →
    2 * N + us.length ≤ fs.length + 2 * gs.length → adds us (M vs) fs * prod (gs.map (P vs)) = 0 := by
  intro us
  induction us with
  | nil =>
    intro fs gs hf hg hl
    exact M_order hF hN _ fs gs rfl hf hg (by simpa using hl)
  | cons u us ih =>
    intro fs gs hf hg hl
    simp only [List.length_cons] at hl
    simp only [adds, add1, add_mul]
    rw [ih fs gs hf hg (by omega), zero_add]
    apply pick_eq_zero
    intro g rest _ hr hlr
    rw [Ring2.mul_assoc, ih rest gs (fun r hr' => hf r (hr r hr')) hg (by omega), mul_zero]

/-- **問題を1つ増やしても、要る個数は、名前の数の半分しか増えない。** -/
theorem step (hF : ∀ f g, F f → F g → F fun v => f v * g v) (hN : Vanish vs F N) {h : Nat} (hv : vs.length = 2 * h)
    (x : V → R) (hx : ∀ v, x v * x v = 0) (fs gs : List (V → R))
    (hf : ∀ f ∈ fs, F f) (hg : ∀ g ∈ gs, F g) (hl : N + h ≤ fs.length + gs.length) :
    prod (fs.map fun f => P vs fun v => x v * f v) * prod (gs.map (P vs)) = 0 := by
  by_cases hk : N ≤ gs.length
  · rw [hN gs hg hk, mul_zero]
  · rw [prod_P x hx, M_expand x hx, Ring2.mul_assoc]
    have h1 : sum ((splits vs).map fun s => prod (s.1.map x) * M s.1 fs) * prod (gs.map (P vs)) = 0 := by
      rw [Ring2.mul_comm, ← sum_mul_left]
      apply sum_eq_zero
      intro s hs
      have hlen := splits_length vs s hs
      have h2 : prod (gs.map (P vs)) * (prod (s.1.map x) * M s.1 fs) =
          prod (s.1.map x) * (M s.1 fs * prod (gs.map (P vs))) := by ac_rfl
      rw [h2]
      by_cases hs1 : s.1.length < fs.length
      · rw [M_short s.1 fs hs1, zero_mul, mul_zero]
      · rw [splits_M vs s hs, adds_order hF hN s.2 fs gs hf hg (by omega), mul_zero]
    rw [h1, mul_zero]

end Order

theorem prod_eq_zero {α : Type} (g : α → R) (l : List α) (a : α) (ha : a ∈ l) (h : g a = 0) : prod (l.map g) = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, prod]
    rcases List.mem_cons.mp ha with h1 | h1
    · rw [← h1, h, zero_mul]
    · rw [ih h1, mul_zero]

theorem prod_filter {α : Type} (g : α → R) (p : α → Bool) (l : List α) :
    prod (l.map g) = prod ((l.filter p).map g) * prod ((l.filter fun a => !p a).map g) := by
  induction l with
  | nil => simp [prod, one_mul]
  | cons a l ih =>
    cases h : p a with
    | true => simp [prod, List.filter_cons, h, ih]; ac_rfl
    | false => simp [prod, List.filter_cons, h, ih]; ac_rfl

theorem filter_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h] <;> omega

/-- 1+1=0 なので、和の2乗は2乗の和になる -/
theorem sum_mul_self {α : Type} (g : α → R) (l : List α) :
    sum (l.map g) * sum (l.map g) = sum (l.map fun a => g a * g a) := by
  induction l with
  | nil => simp [sum, zero_mul]
  | cons a l ih =>
    simp only [List.map_cons, sum, add_mul, Ring2.mul_add, ih]
    generalize sum (l.map fun a => g a * g a) = s
    rw [Ring2.mul_comm (sum (l.map g)) (g a)]
    have : g a * g a + g a * sum (l.map g) + (g a * sum (l.map g) + s) =
        g a * sum (l.map g) + (g a * sum (l.map g) + (g a * g a + s)) := by ac_rfl
    rw [this, add_self_left]

/-- 1 を偶数個たすと 0 -/
theorem sum_ones {α : Type} : ∀ (h : Nat) (l : List α), l.length = 2 * h → sum (l.map fun _ => (1 : R)) = 0
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | h + 1, [], hl => by simp at hl; omega
  | h + 1, [_], hl => by simp at hl; omega
  | h + 1, a :: b :: l, hl => by
    simp only [List.map_cons, sum]
    rw [add_self_left]
    exact sum_ones h l (by simp at hl; omega)

/-! ## 5 これだけ並べると必ず 0(always_even.md の ν(n) の限り) -/

section Problems
variable {Q : Type} (θ : Q → V → R)

/-- 問題の集まり `B`(のうち `L` に入っているもの)に、名前 `v` を付けた項 -/
def term : List Q → (Q → Bool) → V → R
  | [], _, _ => 1
  | p :: L, B, v => cond (B p) (θ p v) 1 * term L B v

theorem term_congr {L : List Q} {A B : Q → Bool} (h : ∀ p ∈ L, A p = B p) (v : V) : term θ L A v = term θ L B v := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [term]
    rw [h p (List.mem_cons_self _ _), ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

variable {θ} (hθ : ∀ p v, θ p v * θ p v = 0)
include hθ

/-- 項どうしの積は、0 か、合わせた集まりの項になる -/
theorem term_mul : ∀ (L : List Q) (A B : Q → Bool), (∀ v, term θ L A v * term θ L B v = 0) ∨
    ∀ v, term θ L A v * term θ L B v = term θ L (fun p => A p || B p) v := by
  intro L A B
  induction L with
  | nil => exact Or.inr fun v => mul_one _
  | cons p L ih =>
    have h : ∀ (a b x y : R), a * x * (b * y) = a * b * (x * y) := by intros; ac_rfl
    rcases ih with ih | ih
    · exact Or.inl fun v => by simp only [term]; rw [h, ih v, mul_zero]
    · cases hA : A p <;> cases hB : B p
      · exact Or.inr fun v => by simp only [term]; rw [h, ih v, hA, hB]; simp [one_mul]
      · exact Or.inr fun v => by simp only [term]; rw [h, ih v, hA, hB]; simp [one_mul]
      · exact Or.inr fun v => by simp only [term]; rw [h, ih v, hA, hB]; simp [mul_one]
      · exact Or.inl fun v => by simp only [term]; rw [h, hA, hB]; simp [hθ, zero_mul]

/-- 名前が偶数個なら、P の2乗はいつも 0。空の集まりの P も 0 -/
theorem P_sq {vs : List V} {h : Nat} (hv : vs.length = 2 * h) (L : List Q) (B : Q → Bool) :
    P vs (term θ L B) * P vs (term θ L B) = 0 := by
  show sum _ * sum _ = 0
  rw [sum_mul_self]
  have h1 : (∀ v, term θ L B v * term θ L B v = 0) ∨ ∀ v, term θ L B v * term θ L B v = 1 := by
    induction L with
    | nil => exact Or.inr fun v => mul_one _
    | cons p L ih =>
      have h : ∀ (a x : R), a * x * (a * x) = a * a * (x * x) := by intros; ac_rfl
      cases hB : B p with
      | true => exact Or.inl fun v => by simp only [term]; rw [h, hB]; simp [hθ, zero_mul]
      | false =>
        rcases ih with ih | ih
        · exact Or.inl fun v => by simp only [term]; rw [h, ih v, mul_zero]
        · exact Or.inr fun v => by simp only [term]; rw [h, ih v, hB]; simp [mul_one]
  rcases h1 with h1 | h1
  · exact sum_eq_zero _ _ fun v _ => h1 v
  · simp only [h1]
    exact sum_ones h vs hv

omit hθ in
/-- 集まり `B` が `L` の中で空なら、項は 1 -/
theorem term_empty {L : List Q} {B : Q → Bool} (hB : ∀ p ∈ L, B p = false) (v : V) : term θ L B v = 1 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [term]
    rw [hB p (List.mem_cons_self _ _), ih fun q hq => hB q (List.mem_cons_of_mem _ hq)]
    exact one_mul _

omit hθ in
theorem P_empty {vs : List V} {h : Nat} (hv : vs.length = 2 * h) {L : List Q} {B : Q → Bool}
    (hB : ∀ p ∈ L, B p = false) : P vs (term θ L B) = 0 := by
  have h1 : term θ L B = fun _ => 1 := funext fun v => term_empty hB v
  rw [h1]
  exact sum_ones h vs hv

omit hθ in
theorem half_lt {a b c n : Nat} (h1 : a + b = c) (h2 : ¬n < a) (h3 : n * 2 < c) : n < b := by omega

omit hθ in
theorem half_le {a b c n : Nat} (h1 : a + b = c) (h2 : ¬n < a) (h3 : n * 2 ≤ c) : n ≤ b := by omega

omit hθ in
/-- `L` の中で見分けのつかない2つの積がいつも 0 なら、`p` を含むものだけ(または含まないものだけ)でも同じ -/
theorem same_filter {p : Q} {L : List Q} {Bs : List (Q → Bool)} {g : (Q → Bool) → R} (q : Bool → Bool)
    (hq : ∀ x y, q x = true → q y = true → x = y)
    (h : ∀ B ∈ Bs, ∀ C ∈ Bs, (∀ r ∈ p :: L, B r = C r) → g B * g C = 0) :
    ∀ B ∈ Bs.filter (fun B => q (B p)), ∀ C ∈ Bs.filter (fun B => q (B p)),
      (∀ r ∈ L, B r = C r) → g B * g C = 0 := by
  intro B hB C hC hBC
  have hB := List.mem_filter.mp hB
  have hC := List.mem_filter.mp hC
  refine h B hB.1 C hC.1 fun r hr => ?_
  rcases List.mem_cons.mp hr with hr | hr
  · subst hr; exact hq _ _ hB.2 hC.2
  · exact hBC r hr

omit hθ in
/-- `L` の中で見分けのつかない2つの積がいつも 0 なら、2^|L| 個より多くかけると 0 -/
theorem pigeon : ∀ (L : List Q) (Bs : List (Q → Bool)) (g : (Q → Bool) → R),
    (∀ B ∈ Bs, ∀ C ∈ Bs, (∀ p ∈ L, B p = C p) → g B * g C = 0) → 2 ^ L.length < Bs.length →
      prod (Bs.map g) = 0 := by
  intro L
  induction L with
  | nil =>
    intro Bs g h hl
    match Bs, h, hl with
    | [], _, hl => simp at hl
    | [_], _, hl => simp at hl
    | B :: C :: Bs, h, _ =>
      simp only [List.map_cons, prod]
      rw [← Ring2.mul_assoc, h B (by simp) C (by simp) (by simp), zero_mul]
  | cons p L ih =>
    intro Bs g h hl
    rw [prod_filter g (fun B => B p) Bs]
    have h1 := filter_length (fun B : Q → Bool => B p) Bs
    simp only [List.length_cons, Nat.pow_succ] at hl
    by_cases h2 : 2 ^ L.length < (Bs.filter fun B => B p).length
    · rw [ih (Bs.filter fun B => B p) g (same_filter id (by decide) h) h2, zero_mul]
    · rw [ih (Bs.filter fun B => !B p) g (same_filter not (by decide) h) (half_lt h1 h2 hl), mul_zero]

omit hθ in
/-- 空の集まりでも 0 になるなら、ちょうど 2^|L| 個でも 0(always_even.md の (ア)) -/
theorem pigeon_empty : ∀ (L : List Q) (Bs : List (Q → Bool)) (g : (Q → Bool) → R),
    (∀ B ∈ Bs, (∀ p ∈ L, B p = false) → g B = 0) →
    (∀ B ∈ Bs, ∀ C ∈ Bs, (∀ p ∈ L, B p = C p) → g B * g C = 0) → 2 ^ L.length ≤ Bs.length →
      prod (Bs.map g) = 0 := by
  intro L
  induction L with
  | nil =>
    intro Bs g h0 _ hl
    match Bs, h0, hl with
    | [], _, hl => simp at hl
    | B :: Bs, h0, _ => exact prod_eq_zero g _ B (by simp) (h0 B (by simp) (by simp))
  | cons p L ih =>
    intro Bs g h0 h hl
    rw [prod_filter g (fun B => B p) Bs]
    have h1 := filter_length (fun B : Q → Bool => B p) Bs
    simp only [List.length_cons, Nat.pow_succ] at hl
    by_cases h2 : 2 ^ L.length < (Bs.filter fun B => B p).length
    · rw [pigeon L (Bs.filter fun B => B p) g (same_filter id (by decide) h) h2, zero_mul]
    · rw [ih (Bs.filter fun B => !B p) g ?_ (same_filter not (by decide) h) (half_le h1 h2 hl), mul_zero]
      intro B hB hB0
      have hB := List.mem_filter.mp hB
      refine h0 B hB.1 fun q hq => ?_
      rcases List.mem_cons.mp hq with hq | hq
      · subst hq; simpa using hB.2
      · exact hB0 q hq

/-- **問題の集まりをこれだけ並べると、P の積は必ず 0 になる。** 名前は 2h 個、問題は |L| 個 -/
theorem vanish {vs : List V} {h : Nat} (hv : vs.length = 2 * h) : ∀ (L : List Q) (i : Nat), i ≤ L.length →
    ∀ Bs : List (Q → Bool), 2 ^ i + (L.length - i) * h ≤ Bs.length →
      prod (Bs.map fun B => P vs (term θ L B)) = 0 := by
  intro L
  induction L with
  | nil =>
    intro i hi Bs hl
    simp at hi
    subst hi
    refine pigeon_empty [] Bs _ (fun B _ hB => P_empty hv hB) (fun B _ C _ _ => ?_) (by simpa using hl)
    rw [show term θ [] B = term θ [] C from rfl]
    exact P_sq hθ hv [] C
  | cons p L ih =>
    intro i hi Bs hl
    by_cases hi' : i = (p :: L).length
    · subst hi'
      refine pigeon_empty (p :: L) Bs _ (fun B _ hB => P_empty hv hB) (fun B _ C _ hBC => ?_) (by simpa using hl)
      rw [show term θ (p :: L) B = term θ (p :: L) C from funext fun v => term_congr θ hBC v]
      exact P_sq hθ hv _ C
    · have hi2 : i ≤ L.length := by simp only [List.length_cons] at hi hi'; omega
      let F : (V → R) → Prop := fun f => (∀ v, f v = 0) ∨ ∃ B, f = term θ L B
      have hF : ∀ f g, F f → F g → F fun v => f v * g v := by
        intro f g hf hg
        rcases hf with hf | ⟨A, rfl⟩
        · exact Or.inl fun v => by simp only [hf v, zero_mul]
        · rcases hg with hg | ⟨B, rfl⟩
          · exact Or.inl fun v => by simp only [hg v, mul_zero]
          · rcases term_mul hθ L A B with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨_, funext h1⟩
      have hN : Vanish vs F (2 ^ i + (L.length - i) * h) := by
        intro gs hg hgl
        have h1 : prod (gs.map (P vs)) = 0 ∨ ∃ Cs : List (Q → Bool), gs = Cs.map (term θ L) := by
          clear hgl
          induction gs with
          | nil => exact Or.inr ⟨[], rfl⟩
          | cons g gs ihg =>
            rcases hg g (List.mem_cons_self _ _) with h2 | ⟨B, h2⟩
            · left
              have h3 : P vs g = 0 := sum_eq_zero _ _ fun v _ => h2 v
              exact prod_eq_zero _ _ g (List.mem_cons_self _ _) h3
            · rcases ihg fun g' hg' => hg g' (List.mem_cons_of_mem _ hg') with h3 | ⟨Cs, h3⟩
              · left; simp only [List.map_cons, prod]; rw [h3, mul_zero]
              · right; exact ⟨B :: Cs, by rw [h2, h3]; rfl⟩
        rcases h1 with h1 | ⟨Cs, rfl⟩
        · exact h1
        · rw [List.map_map]
          exact ih i hi2 Cs (by simpa using hgl)
      rw [prod_filter _ (fun B => B p) Bs]
      have h1 : (Bs.filter fun B => B p).map (fun B => P vs (term θ (p :: L) B)) =
          ((Bs.filter fun B => B p).map (term θ L)).map fun f => P vs fun v => θ p v * f v := by
        rw [List.map_map]
        apply List.map_congr_left
        intro B hB
        have := (List.mem_filter.mp hB).2
        simp only [Function.comp, term, this, cond_true]
      have h2 : (Bs.filter fun B => !B p).map (fun B => P vs (term θ (p :: L) B)) =
          ((Bs.filter fun B => !B p).map (term θ L)).map (P vs) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro B hB
        have := (List.mem_filter.mp hB).2
        have h3 : B p = false := by simpa using this
        simp only [Function.comp, term, h3, cond_false, one_mul]
      rw [h1, h2]
      have h4 := filter_length (fun B : Q → Bool => B p) Bs
      refine step hF hN hv (θ p) (hθ p) _ _ ?_ ?_ ?_
      · intro f hf; obtain ⟨B, _, rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨B, rfl⟩
      · intro f hf; obtain ⟨B, _, rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨B, rfl⟩
      · simp only [List.length_map]
        rw [h4]
        refine Nat.le_trans (Nat.le_of_eq ?_) hl
        have h5 : (p :: L).length - i = (L.length - i) + 1 := Nat.succ_sub hi2
        rw [h5, Nat.succ_mul, Nat.add_assoc]

end Problems
end Names

/-! ## 6 2乗すると 0 になる文字を用意する -/

/-- 0 と 1 だけの世界 -/
instance : Ring2 Bool where
  add := xor
  mul := and
  zero := false
  one := true
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_self := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_add := by decide

/-- 文字を1つ増やした世界。⟨a, b⟩ は a + b×(新しい文字) を表す -/
@[ext] structure Letter (R : Type) where
  a : R
  b : R

instance {R : Type} [Ring2 R] : Ring2 (Letter R) where
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  mul x y := ⟨x.a * y.a, x.a * y.b + x.b * y.a⟩
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add_comm x y := Letter.ext (Ring2.add_comm x.a y.a) (Ring2.add_comm x.b y.b)
  add_assoc x y z := Letter.ext (Ring2.add_assoc x.a y.a z.a) (Ring2.add_assoc x.b y.b z.b)
  zero_add x := Letter.ext (zero_add x.a) (zero_add x.b)
  add_self x := Letter.ext (add_self x.a) (add_self x.b)
  mul_comm x y := Letter.ext (Ring2.mul_comm x.a y.a) (by
    show x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a
    ac_rfl)
  mul_assoc x y z := Letter.ext (Ring2.mul_assoc x.a y.a z.a) (by
    show x.a * y.a * z.b + (x.a * y.b + x.b * y.a) * z.a = x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a)
    rw [add_mul, Ring2.mul_add]
    ac_rfl)
  one_mul x := Letter.ext (one_mul x.a) (by
    show 1 * x.b + 0 * x.a = x.b
    rw [one_mul, zero_mul, add_zero])
  mul_add x y z := Letter.ext (Ring2.mul_add x.a y.a z.a) (by
    show x.a * (y.b + z.b) + x.b * (y.a + z.a) = x.a * y.b + x.b * y.a + (x.a * z.b + x.b * z.a)
    rw [Ring2.mul_add, Ring2.mul_add]
    ac_rfl)

/-- 重なりのない並び `ks` の1つ1つに、2乗すると 0 になる文字を割り当てて、全部の積が 0 にならないようにできる -/
theorem exists_letters {κ : Type} [DecidableEq κ] : ∀ ks : List κ, ks.Nodup →
    ∃ (R : Type) (_ : Ring2 R) (g : κ → R), (∀ k, g k * g k = 0) ∧ prod (ks.map g) ≠ 0
  | [], _ => ⟨Bool, inferInstance, fun _ => false, fun _ => rfl, fun h => Bool.noConfusion (show true = false from h)⟩
  | k :: ks, h => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp h
    obtain ⟨R, inst, g, hg, hp⟩ := exists_letters ks hks
    let g' : κ → Letter R := fun x => if x = k then ⟨0, 1⟩ else ⟨g x, 0⟩
    have g'k : g' k = ⟨0, 1⟩ := if_pos rfl
    have g'x : ∀ x, x ≠ k → g' x = ⟨g x, 0⟩ := fun x hx => if_neg hx
    refine ⟨Letter R, inferInstance, g', ?_, ?_⟩
    · intro x
      by_cases hx : x = k
      · rw [hx, g'k]
        exact Letter.ext (mul_zero 0) (by show (0 : R) * 1 + 1 * 0 = 0; rw [zero_mul, mul_zero, add_zero])
      · rw [g'x x hx]
        exact Letter.ext (hg x) (by show g x * 0 + 0 * g x = 0; rw [zero_mul, mul_zero, add_zero])
    · have h1 : ∀ l : List κ, k ∉ l → prod (l.map g') = ⟨prod (l.map g), 0⟩ := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x l ih =>
          intro hl
          simp only [List.mem_cons, not_or] at hl
          simp only [List.map_cons, prod]
          rw [ih hl.2, g'x x (Ne.symm hl.1)]
          exact Letter.ext rfl (by show g x * 0 + 0 * prod (l.map g) = 0; rw [zero_mul, mul_zero, add_zero])
      intro h2
      simp only [List.map_cons, prod] at h2
      rw [h1 ks hk, g'k] at h2
      have h3 : (0 : R) * 0 + 1 * prod (ks.map g) = 0 := congrArg Letter.b h2
      rw [zero_mul, zero_add, one_mul] at h3
      exact hp h3

/-! ## 7 並びの道具 -/

/-- 重なりのない並びが別の並びに含まれるなら、長さはそれ以下 -/
theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L S : List α), L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length := by
  intro L
  induction L with
  | nil => intro S _ _; simp
  | cons x L ih =>
    intro S hn hs
    have hx : x ∈ S := hs x (List.mem_cons_self x L)
    have hn' := List.nodup_cons.mp hn
    have h1 : ∀ y ∈ L, y ∈ S.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro h; subst h; exact hn'.1 hy
      exact (List.mem_erase_of_ne hne).mpr (hs y (List.mem_cons_of_mem x hy))
    have h2 := ih (S.erase x) hn'.2 h1
    have h3 := List.length_erase_of_mem hx
    have h4 : 0 < S.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-- 2つ以上並んでいれば、`r` と違うものがある -/
theorem exists_ne {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (h : 2 ≤ l.length) (r : α) : ∃ x, x ≠ r := by
  match l, hl, h with
  | [], _, h => simp at h
  | [_], _, h => simp at h
  | a :: b :: _, h, _ =>
    by_cases har : a = r
    · exact ⟨b, fun hbr => (List.nodup_cons.mp h).1 (by rw [har, ← hbr]; exact List.mem_cons_self _ _)⟩
    · exact ⟨a, har⟩

/-- 種類の数が限られているので、違うものを違うものへ送る付けかえは、どれにも届く -/
theorem surjective_of_injective {S : Type} [DecidableEq S] (Ss : List S) (hSs : Ss.Nodup) (σ : S → S)
    (hσ : ∀ r ∈ Ss, σ r ∈ Ss) (h : ∀ r ∈ Ss, ∀ r' ∈ Ss, σ r = σ r' → r = r') (s : S) (hs : s ∈ Ss) :
    ∃ r ∈ Ss, σ r = s := by
  apply Classical.byContradiction
  intro hno
  have h1 : (s :: Ss.map σ).length ≤ Ss.length := by
    apply length_le_of_subset
    · refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro h2
        obtain ⟨r, hr, hrs⟩ := List.mem_map.mp h2
        exact hno ⟨r, hr, hrs⟩
      · show List.Pairwise _ (List.map _ _)
        rw [List.pairwise_map]
        exact List.Pairwise.imp_of_mem (fun ha hb hab h2 => hab (h _ ha _ hb h2)) hSs
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact hs
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hσ r hr
  rw [List.length_cons, List.length_map] at h1
  omega

/-- 2つの並びから1つずつ取った組、全部 -/
def product {α β : Type} (l : List α) (m : List β) : List (α × β) := l.bind fun a => m.map fun b => (a, b)

theorem mem_product {α β : Type} {l : List α} {m : List β} {x : α × β} : x ∈ product l m ↔ x.1 ∈ l ∧ x.2 ∈ m := by
  unfold product
  rw [List.mem_bind]
  constructor
  · rintro ⟨a, ha, hx⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ⟨ha, hb⟩
  · intro ⟨h1, h2⟩
    exact ⟨x.1, h1, List.mem_map.mpr ⟨x.2, h2, rfl⟩⟩

theorem product_nodup {α β : Type} {l : List α} {m : List β} (hl : l.Nodup) (hm : m.Nodup) : (product l m).Nodup := by
  unfold product
  show List.Pairwise _ (List.bind _ _)
  rw [List.pairwise_bind]
  refine ⟨?_, ?_⟩
  · intro a _
    exact List.Pairwise.map _ (fun x y hxy h => hxy (congrArg Prod.snd h)) hm
  · refine List.Pairwise.imp ?_ hl
    intro a a' hne x hx y hy hxy
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
    exact hne (congrArg Prod.fst hxy)

theorem product_length {α β : Type} (l : List α) (m : List β) : (product l m).length = l.length * m.length := by
  induction l with
  | nil => simp [product]
  | cons a l ih =>
    have h : product (a :: l) m = (m.map fun b => (a, b)) ++ product l m := rfl
    rw [h, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]

section Lists
variable {R : Type} [Ring2 R]

theorem sum_bind {α β : Type} (g : β → R) (k : α → List β) (l : List α) :
    sum ((l.bind k).map g) = sum (l.map fun a => sum ((k a).map g)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.bind_cons, List.map_append, sum_append, ih]; rfl

theorem prod_bind {α β : Type} (g : β → R) (k : α → List β) (l : List α) :
    prod ((l.bind k).map g) = prod (l.map fun a => prod ((k a).map g)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.bind_cons, List.map_append, prod_append, ih]; rfl

theorem prod_perm {l m : List R} (h : l.Perm m) : prod l = prod m := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [prod, ih]
  | swap a b l => simp only [prod]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- 重なりがなくて、中身が同じなら、積は同じ -/
theorem prod_same {α : Type} [DecidableEq α] (g : α → R) : ∀ (l m : List α), l.Nodup → m.Nodup →
    (∀ x, x ∈ l ↔ x ∈ m) → prod (l.map g) = prod (m.map g) := by
  intro l
  induction l with
  | nil =>
    intro m _ _ h
    cases m with
    | nil => rfl
    | cons b m => exact absurd ((h b).mpr (List.mem_cons_self _ _)) (List.not_mem_nil _)
  | cons a l ih =>
    intro m hl hm h
    obtain ⟨hal, hl'⟩ := List.nodup_cons.mp hl
    have ha : a ∈ m := (h a).mp (List.mem_cons_self _ _)
    rw [prod_perm ((List.perm_cons_erase ha).map g)]
    simp only [List.map_cons, prod]
    rw [ih (m.erase a) hl' (hm.erase _)]
    intro x
    rw [List.Nodup.mem_erase_iff hm, ← h x, List.mem_cons]
    constructor
    · intro hx; exact ⟨fun h1 => hal (h1 ▸ hx), Or.inr hx⟩
    · intro ⟨h1, h2⟩; exact h2.resolve_left h1

theorem prod_mem {α : Type} (g : α → R) (l : List α) (a : α) (ha : a ∈ l) : ∃ c, prod (l.map g) = g a * c := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, prod]
    rcases List.mem_cons.mp ha with h | h
    · subst h; exact ⟨_, rfl⟩
    · obtain ⟨c, hc⟩ := ih h
      exact ⟨g b * c, by rw [hc]; ac_rfl⟩

theorem prod_mem_two {α : Type} (g : α → R) (l : List α) (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ c, prod (l.map g) = g a * g b * c := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, prod]
    rcases List.mem_cons.mp ha with h | h <;> rcases List.mem_cons.mp hb with h' | h'
    · exact absurd (h.trans h'.symm) hab
    · subst h
      obtain ⟨c, hc⟩ := prod_mem g l b h'
      exact ⟨c, by rw [hc]; ac_rfl⟩
    · subst h'
      obtain ⟨c, hc⟩ := prod_mem g l a h
      exact ⟨c, by rw [hc]; ac_rfl⟩
    · obtain ⟨c, hc⟩ := ih h h'
      exact ⟨g x * c, by rw [hc]; ac_rfl⟩

theorem term_eq {Q V : Type} (θ : Q → V → R) (L : List Q) (B : Q → Bool) (v : V) :
    term θ L B v = prod ((L.filter B).map fun p => θ p v) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    cases h : B p with
    | true => simp only [term, h, cond_true, List.filter_cons, if_true, List.map_cons, prod, ih]
    | false => simp only [term, h, cond_false, List.filter_cons, Bool.false_eq_true, if_false, ih, one_mul]

/-- 0 でない同じものを何個か足して 0 になるなら、個数は偶数 -/
theorem even_of_sum {α : Type} (q : α → Bool) (z : R) (hz : z ≠ 0) (l : List α)
    (h : sum (l.map fun a => cond (q a) z 0) = 0) : (l.filter q).length % 2 = 0 := by
  have h1 : sum (l.map fun a => cond (q a) z 0) = if (l.filter q).length % 2 = 0 then 0 else z := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, sum, ih, List.filter_cons]
      cases q a with
      | false => simp only [cond_false, zero_add, Bool.false_eq_true, if_false]
      | true =>
        simp only [cond_true, if_true, List.length_cons]
        by_cases h2 : (l.filter q).length % 2 = 0
        · rw [if_pos h2, if_neg (by omega), add_zero]
        · rw [if_neg h2, if_pos (by omega), add_self]
  rw [h1] at h
  apply Classical.byContradiction
  intro h2
  rw [if_neg h2] at h
  exact hz h

end Lists

/-! ## 8 グループと、名前の付け方 -/

section Groups
variable {S Q : Type}

/-- `f (r, p)` は、記憶 `r` の、問題 `p` の入っているグループの代表。`R` は代表を並べたもの -/
structure Groups (f : S × Q → S × Q) (R : List (S × Q)) : Prop where
  nodup : R.Nodup
  fixed : ∀ ρ ∈ R, f ρ = ρ
  mem : ∀ x, f x ∈ R
  same : ∀ x, (f x).1 = x.1

variable [DecidableEq S] [DecidableEq Q]

/-- 名前を付けかえる記憶 `Ss` のグループのうち、問題 `p0` の入っていないもの -/
def free (f : S × Q → S × Q) (R : List (S × Q)) (p0 : Q) (Ss : List S) : List (S × Q) :=
  (R.filter fun ρ => decide (ρ.1 ∈ Ss)).filter fun ρ => !decide (f (ρ.1, p0) = ρ)

/-- `Gs` に並んだグループに、`Ss` の名前を1つずつ付ける付け方を、全部並べたもの。
    `Gs` にないグループの名前は、もとの記憶のまま -/
def namings (Ss : List S) : List (S × Q) → List (S × Q → S)
  | [] => [Prod.fst]
  | ρ :: Gs => Ss.bind fun v => (namings Ss Gs).map fun a x => if x = ρ then v else a x

/-- どの問題でも、`Ss` の記憶の名前が全部違う -/
def Valid (f : S × Q → S × Q) (L : List Q) (Ss : List S) (a : S × Q → S) : Prop :=
  ∀ p ∈ L, ∀ r ∈ Ss, ∀ r' ∈ Ss, a (f (r, p)) = a (f (r', p)) → r = r'

instance (f : S × Q → S × Q) (L : List Q) (Ss : List S) (a : S × Q → S) : Decidable (Valid f L Ss a) := by
  unfold Valid; infer_instance

theorem mem_namings {Ss : List S} : ∀ {Gs : List (S × Q)} {a : S × Q → S}, a ∈ namings Ss Gs →
    (∀ ρ ∈ Gs, a ρ ∈ Ss) ∧ ∀ ρ, ρ ∉ Gs → a ρ = ρ.1 := by
  intro Gs
  induction Gs with
  | nil => intro a h; simp only [namings, List.mem_singleton] at h; subst h; exact ⟨by simp, fun _ _ => rfl⟩
  | cons ρ Gs ih =>
    intro a h
    simp only [namings, List.mem_bind, List.mem_map] at h
    obtain ⟨v, hv, b, hb, rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih hb
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxρ : x = ρ
      · simp only [hxρ, if_true]; exact hv
      · simp only [hxρ, if_false]; exact h1 x ((List.mem_cons.mp hx).resolve_left hxρ)
    · have hxρ : x ≠ ρ := fun h => hx (h ▸ List.mem_cons_self _ _)
      simp only [hxρ, if_false]
      exact h2 x fun h => hx (List.mem_cons_of_mem _ h)

/-- もとの名前の付け方も入っている -/
theorem self_mem_namings {Ss : List S} : ∀ {Gs : List (S × Q)}, (∀ ρ ∈ Gs, ρ.1 ∈ Ss) → Prod.fst ∈ namings Ss Gs := by
  intro Gs
  induction Gs with
  | nil => intro _; simp [namings]
  | cons ρ Gs ih =>
    intro h
    simp only [namings, List.mem_bind, List.mem_map]
    refine ⟨ρ.1, h ρ (List.mem_cons_self _ _), Prod.fst, ih fun x hx => h x (List.mem_cons_of_mem _ hx), ?_⟩
    funext x
    by_cases hx : x = ρ
    · rw [if_pos hx, hx]
    · rw [if_neg hx]

/-- 同じ付け方は2回並んでいない -/
theorem namings_nodup {Ss : List S} (hSs : Ss.Nodup) : ∀ {Gs : List (S × Q)}, Gs.Nodup → (namings Ss Gs).Nodup := by
  intro Gs
  induction Gs with
  | nil => intro _; simp [namings]
  | cons ρ Gs ih =>
    intro h
    obtain ⟨hρ, hGs⟩ := List.nodup_cons.mp h
    show List.Pairwise _ (List.bind _ _)
    rw [List.pairwise_bind]
    refine ⟨?_, ?_⟩
    · intro v _
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (ih hGs)
      intro a b ha hb hab h1
      apply hab
      funext x
      by_cases hx : x = ρ
      · rw [hx, (mem_namings ha).2 ρ hρ, (mem_namings hb).2 ρ hρ]
      · have h2 := congrFun h1 x
        simp only [hx, if_false] at h2
        exact h2
    · refine List.Pairwise.imp ?_ hSs
      intro v v' hv x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      have h2 := congrFun hxy ρ
      simp only [if_true] at h2
      exact hv h2

/-- P の積を開くと、名前の付け方全部にわたる和になる -/
theorem sum_namings {R : Type} [Ring2 R] (t : S × Q → S → R) (Ss : List S) : ∀ {Gs : List (S × Q)}, Gs.Nodup →
    sum ((namings Ss Gs).map fun a => prod (Gs.map fun ρ => t ρ (a ρ))) = prod (Gs.map fun ρ => P Ss (t ρ)) := by
  intro Gs
  induction Gs with
  | nil => intro _; simp [namings, sum, prod, add_zero]
  | cons ρ Gs ih =>
    intro h
    obtain ⟨hρ, hGs⟩ := List.nodup_cons.mp h
    simp only [namings, sum_bind, List.map_map]
    have h1 : ∀ v, sum ((namings Ss Gs).map ((fun a : S × Q → S => prod ((ρ :: Gs).map fun ρ => t ρ (a ρ))) ∘
        fun a x => if x = ρ then v else a x)) = prod (Gs.map fun ρ => P Ss (t ρ)) * t ρ v := by
      intro v
      rw [← ih hGs, Ring2.mul_comm, ← sum_mul_left]
      congr 1
      apply List.map_congr_left
      intro a _
      have h2 : (Gs.map fun x => t x (if x = ρ then v else a x)) = Gs.map fun x => t x (a x) := by
        apply List.map_congr_left
        intro x hx
        have hne : x ≠ ρ := fun he => hρ (he ▸ hx)
        rw [if_neg hne]
      simp only [Function.comp, List.map_cons, prod, if_true, h2]
    rw [List.map_congr_left fun v _ => h1 v, sum_mul_left, Ring2.mul_comm]
    rfl

/-- **グループが多すぎると、名前の付け方の数は偶数になる。**
    `Ss` は名前を付けかえる記憶で、2h 種類。`L` は `p0` のほかの問題を並べたもの。
    問題 `p0` の入っているグループの名前は、もとのままとする(付けかえただけのものを1つと数えるため) -/
theorem even_namings {f : S × Q → S × Q} {R : List (S × Q)} (hg : Groups f R) (Ss : List S) (hSs : Ss.Nodup)
    {h : Nat} (hh : Ss.length = 2 * h) (p0 : Q) (L : List Q) (hL : L.Nodup) (i : Nat) (hi : i ≤ L.length)
    (hcount : 2 ^ i + (L.length - i) * h ≤ (free f R p0 Ss).length) :
    ((namings Ss (free f R p0 Ss)).filter fun a => decide (Valid f L Ss a)).length % 2 = 0 := by
  let Act := R.filter fun ρ => decide (ρ.1 ∈ Ss)
  let B : S × Q → Q → Bool := fun ρ p => decide (f (ρ.1, p) = ρ)
  have hActn : Act.Nodup := hg.nodup.sublist (List.filter_sublist _)
  have hfn : (free f R p0 Ss).Nodup := hActn.sublist (List.filter_sublist _)
  have hAct : ∀ ρ, ρ ∈ Act ↔ ρ ∈ R ∧ ρ.1 ∈ Ss := by
    intro ρ
    show ρ ∈ List.filter _ _ ↔ _
    rw [List.mem_filter]
    simp
  -- 問題と名前の組ごとに、2乗すると 0 になる文字を用意する
  obtain ⟨A, inst, g, hsq, hne⟩ := exists_letters (product L Ss) (product_nodup hL hSs)
  let θ : Q → S → A := fun p v => g (p, v)
  have hθ : ∀ p v, θ p v * θ p v = 0 := fun p v => hsq (p, v)
  let t : S × Q → S → A := fun ρ v => term θ L (B ρ) v
  have hterm : ∀ p ∈ L, ∀ ρ : S × Q, f (ρ.1, p) = ρ → ∀ v, ∃ e, t ρ v = θ p v * e := by
    intro p hp ρ hρ v
    show ∃ e, term θ L (B ρ) v = _
    rw [term_eq]
    exact prod_mem (fun p => θ p v) _ p (List.mem_filter.mpr ⟨hp, decide_eq_true hρ⟩)
  -- 付け方 a の項は、名前が重ならなければ全部の文字の積、重なれば 0
  have key : ∀ a ∈ namings Ss (free f R p0 Ss), prod (Act.map fun ρ => t ρ (a ρ)) =
      cond (decide (Valid f L Ss a)) (prod ((product L Ss).map g)) 0 := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_namings ha
    have haS : ∀ ρ, ρ.1 ∈ Ss → a ρ ∈ Ss := by
      intro ρ hρ
      by_cases h1 : ρ ∈ free f R p0 Ss
      · exact ha1 ρ h1
      · rw [ha2 ρ h1]; exact hρ
    by_cases hv : Valid f L Ss a
    · rw [decide_eq_true hv, cond_true]
      let keys : List (Q × S) := Act.bind fun ρ => (L.filter (B ρ)).map fun p => (p, a ρ)
      have h1 : prod (Act.map fun ρ => t ρ (a ρ)) = prod (keys.map g) := by
        show _ = prod ((Act.bind fun ρ => (L.filter (B ρ)).map fun p => (p, a ρ)).map g)
        rw [prod_bind]
        congr 1
        apply List.map_congr_left
        intro ρ _
        show term θ L (B ρ) (a ρ) = prod (((L.filter (B ρ)).map _).map g)
        rw [term_eq, List.map_map]
        rfl
      rw [h1]
      apply prod_same g keys (product L Ss) _ (product_nodup hL hSs)
      · intro ⟨p, v⟩
        show (p, v) ∈ Act.bind _ ↔ _
        rw [mem_product, List.mem_bind]
        constructor
        · rintro ⟨ρ, hρ, hx⟩
          obtain ⟨q, hq, hqv⟩ := List.mem_map.mp hx
          have e1 : q = p := congrArg Prod.fst hqv
          have e2 : a ρ = v := congrArg Prod.snd hqv
          subst e1; subst e2
          exact ⟨(List.mem_filter.mp hq).1, haS ρ ((hAct ρ).mp hρ).2⟩
        · intro ⟨hp, hv'⟩
          obtain ⟨r, hr, hrv⟩ := surjective_of_injective Ss hSs (fun r => a (f (r, p)))
            (fun r hr => haS _ (by rw [hg.same]; exact hr)) (hv p hp) v hv'
          refine ⟨f (r, p), (hAct _).mpr ⟨hg.mem _, by rw [hg.same]; exact hr⟩, List.mem_map.mpr ⟨p, ?_, ?_⟩⟩
          · exact List.mem_filter.mpr ⟨hp, decide_eq_true (by rw [hg.same])⟩
          · exact Prod.ext rfl hrv
      · show List.Pairwise _ (Act.bind _)
        rw [List.pairwise_bind]
        refine ⟨?_, ?_⟩
        · intro ρ _
          exact List.Pairwise.map _ (fun a b hab h1 => hab (congrArg Prod.fst h1)) (hL.sublist (List.filter_sublist _))
        · refine List.Pairwise.imp_of_mem ?_ hActn
          intro ρ ρ' hρ hρ' hne x hx y hy hxy
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
          have e1 : p = q := congrArg Prod.fst hxy
          have e2 : a ρ = a ρ' := congrArg Prod.snd hxy
          subst e1
          have e3 := of_decide_eq_true (List.mem_filter.mp hp).2
          have e4 := of_decide_eq_true (List.mem_filter.mp hq).2
          rw [← e3, ← e4] at e2
          have e5 := hv p (List.mem_filter.mp hp).1 ρ.1 ((hAct ρ).mp hρ).2 ρ'.1 ((hAct ρ').mp hρ').2 e2
          rw [e5] at e3
          exact hne (e3.symm.trans e4)
    · rw [decide_eq_false hv, cond_false]
      -- 問題 p で、違う記憶 r と r' に同じ名前が付いている
      obtain ⟨p, hp, r, hr, r', hr', heq, hrr⟩ :
          ∃ p ∈ L, ∃ r ∈ Ss, ∃ r' ∈ Ss, a (f (r, p)) = a (f (r', p)) ∧ r ≠ r' := by
        apply Classical.byContradiction
        intro h1
        apply hv
        intro p hp r hr r' hr' h2
        apply Classical.byContradiction
        intro h3
        exact h1 ⟨p, hp, r, hr, r', hr', h2, h3⟩
      have e1 : (f (r, p)).1 = r := hg.same _
      have e2 : (f (r', p)).1 = r' := hg.same _
      obtain ⟨d, hd⟩ := prod_mem_two (fun ρ => t ρ (a ρ)) Act (f (r, p)) (f (r', p))
        ((hAct _).mpr ⟨hg.mem _, by rw [e1]; exact hr⟩) ((hAct _).mpr ⟨hg.mem _, by rw [e2]; exact hr'⟩)
        (fun h1 => hrr (by rw [← e1, ← e2, h1]))
      rw [hd]
      obtain ⟨x, hx⟩ := hterm p hp (f (r, p)) (by rw [e1]) (a (f (r, p)))
      obtain ⟨y, hy⟩ := hterm p hp (f (r', p)) (by rw [e2]) (a (f (r', p)))
      show t _ _ * t _ _ * d = 0
      rw [hx, hy, ← heq]
      have : θ p (a (f (r, p))) * x * (θ p (a (f (r, p))) * y) * d =
          θ p (a (f (r, p))) * θ p (a (f (r, p))) * (x * y * d) := by ac_rfl
      rw [this, hθ, zero_mul]
  -- 全部足すと 0
  apply even_of_sum _ _ hne
  rw [← List.map_congr_left key]
  let c := prod ((Act.filter fun ρ => decide (f (ρ.1, p0) = ρ)).map fun ρ => t ρ ρ.1)
  have h1 : ((namings Ss (free f R p0 Ss)).map fun a => prod (Act.map fun ρ => t ρ (a ρ))) =
      (namings Ss (free f R p0 Ss)).map fun a => c * prod ((free f R p0 Ss).map fun ρ => t ρ (a ρ)) := by
    apply List.map_congr_left
    intro a ha
    rw [prod_filter (fun ρ => t ρ (a ρ)) (fun ρ => decide (f (ρ.1, p0) = ρ)) Act]
    have h2 : ((Act.filter fun ρ => decide (f (ρ.1, p0) = ρ)).map fun ρ => t ρ (a ρ)) =
        (Act.filter fun ρ => decide (f (ρ.1, p0) = ρ)).map fun ρ => t ρ ρ.1 := by
      apply List.map_congr_left
      intro ρ hρ
      have h3 := of_decide_eq_true (List.mem_filter.mp hρ).2
      have h4 : ρ ∉ free f R p0 Ss := by
        intro h5
        have h6 := (List.mem_filter.mp h5).2
        rw [decide_eq_true h3] at h6
        simp at h6
      rw [(mem_namings ha).2 ρ h4]
    rw [h2]
    rfl
  have h2 := vanish hθ hh L i hi ((free f R p0 Ss).map B) (by simpa using hcount)
  rw [List.map_map] at h2
  rw [h1, sum_mul_left, sum_namings t Ss hfn]
  have h3 : prod ((free f R p0 Ss).map fun ρ => P Ss (t ρ)) = 0 := h2
  rw [h3, mul_zero]

/-- **グループが多すぎると、名前の付け方がもう1つある。** もとの付け方が1つあって、全部で偶数だから。
    `σ p r` は、問題 `p` の所での、記憶 `r` の新しい名前 -/
theorem other_naming {f : S × Q → S × Q} {R : List (S × Q)} (hg : Groups f R) (Ss : List S) (hSs : Ss.Nodup)
    {h : Nat} (hh : Ss.length = 2 * h) (p0 : Q) (L : List Q) (hL : L.Nodup) (hall : ∀ p, p = p0 ∨ p ∈ L)
    (i : Nat) (hi : i ≤ L.length) (hcount : 2 ^ i + (L.length - i) * h ≤ (free f R p0 Ss).length) :
    ∃ σ : Q → S → S, (∀ r, σ p0 r = r) ∧ (∀ p r r', σ p r = σ p r' → r = r') ∧
      (∀ r p q, f (r, p) = f (r, q) → σ p r = σ q r) ∧ ∃ p r, σ p r ≠ r := by
  have hfree : ∀ ρ ∈ free f R p0 Ss, ρ ∈ R ∧ ρ.1 ∈ Ss ∧ f (ρ.1, p0) ≠ ρ := by
    intro ρ hρ
    have h1 := List.mem_filter.mp hρ
    have h2 := List.mem_filter.mp h1.1
    exact ⟨h2.1, by simpa using h2.2, by simpa using h1.2⟩
  -- もとの付け方
  have hself : Prod.fst ∈ (namings Ss (free f R p0 Ss)).filter fun a => decide (Valid f L Ss a) := by
    refine List.mem_filter.mpr ⟨self_mem_namings fun ρ hρ => (hfree ρ hρ).2.1, decide_eq_true ?_⟩
    intro p _ r _ r' _ h1
    rwa [hg.same, hg.same] at h1
  have heven := even_namings hg Ss hSs hh p0 L hL i hi hcount
  have hn : ((namings Ss (free f R p0 Ss)).filter fun a => decide (Valid f L Ss a)).Nodup :=
    (namings_nodup hSs ((hg.nodup.sublist (List.filter_sublist _)).sublist (List.filter_sublist _))).sublist
      (List.filter_sublist _)
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ (namings Ss (free f R p0 Ss)).filter fun a => decide (Valid f L Ss a), a ≠ Prod.fst := by
    match (namings Ss (free f R p0 Ss)).filter fun a => decide (Valid f L Ss a), hself, heven, hn with
    | [], h1, _, _ => simp at h1
    | [_], _, h1, _ => simp at h1
    | a :: b :: _, _, _, h1 =>
      by_cases h2 : a = Prod.fst
      · exact ⟨b, by simp, fun h3 => (List.nodup_cons.mp h1).1 (by rw [h2, ← h3]; exact List.mem_cons_self _ _)⟩
      · exact ⟨a, by simp, h2⟩
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  have hv : Valid f L Ss a := of_decide_eq_true ha2
  obtain ⟨h1, h2⟩ := mem_namings ha1
  have hb0 : ∀ r, a (f (r, p0)) = r := by
    intro r
    rw [h2 _ fun h3 => (hfree _ h3).2.2 (by rw [hg.same]), hg.same]
  have hbS : ∀ r p, r ∈ Ss → a (f (r, p)) ∈ Ss := by
    intro r p hr
    by_cases h3 : f (r, p) ∈ free f R p0 Ss
    · exact h1 _ h3
    · rw [h2 _ h3, hg.same]; exact hr
  have hbN : ∀ r p, r ∉ Ss → a (f (r, p)) = r := by
    intro r p hr
    rw [h2 _ fun h3 => hr (by have := (hfree _ h3).2.1; rwa [hg.same] at this), hg.same]
  refine ⟨fun p r => a (f (r, p)), hb0, ?_, ?_, ?_⟩
  · intro p r r' h7
    have h7 : a (f (r, p)) = a (f (r', p)) := h7
    by_cases hr : r ∈ Ss <;> by_cases hr' : r' ∈ Ss
    · rcases hall p with hp | hp
      · rw [hp, hb0, hb0] at h7; exact h7
      · exact hv p hp r hr r' hr' h7
    · have h8 := hbS r p hr
      rw [h7, hbN r' p hr'] at h8
      exact absurd h8 hr'
    · have h8 := hbS r' p hr'
      rw [← h7, hbN r p hr] at h8
      exact absurd h8 hr
    · rwa [hbN r p hr, hbN r' p hr'] at h7
  · intro r p q h7
    show a (f (r, p)) = a (f (r, q))
    rw [h7]
  · apply Classical.byContradiction
    intro h7
    apply hne
    funext ρ
    by_cases h8 : ρ ∈ free f R p0 Ss
    · have h9 : f ρ = ρ := hg.fixed ρ (hfree ρ h8).1
      apply Classical.byContradiction
      intro h10
      exact h7 ⟨ρ.2, ρ.1, by show a (f (ρ.1, ρ.2)) ≠ ρ.1; rw [show ((ρ.1, ρ.2) : S × Q) = ρ from rfl, h9]; exact h10⟩
    · exact h2 ρ h8

end Groups

/-! ## 9 名前の付けかえは、答えの合う筆算になる -/

section Machines
variable {S Q D : Type}

/-- かけ算に似た筆算。
    * differ: 同じ1桁の問題でも、記憶が違えば答えが違う
    * reach: どの記憶も、何かの問題を読めば出てくる -/
structure Good (A : Machine S Q D) (s0 : S) : Prop where
  differ : ∀ p r r', A.out r p = A.out r' p → r = r'
  reach : ∀ r, ∃ u, run A s0 u = r

theorem run_append (M : Machine S Q D) (u v : List Q) (s : S) : run M s (u ++ v) = run M (run M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih => simp [run, ih]

theorem answer_append (M : Machine S Q D) (u v : List Q) (s : S) :
    answer M s (u ++ v) = answer M s u ++ answer M (run M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih => simp [run, answer, ih]

theorem answer_length (M : Machine S Q D) (w : List Q) (s : S) : (answer M s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons p u ih => simp [answer, ih]

theorem answer_cons (M : Machine S Q D) (s : S) (p : Q) (w : List Q) :
    answer M s (p :: w) = M.out s p :: answer M (M.next s p) w := rfl

/-- 同じ答えなら、途中のどの桁でも答えが同じ -/
theorem out_at {A M : Machine S Q D} {s0 : S} {w u v : List Q} {p : Q}
    (h : answer M s0 w = answer A s0 w) (hw : w = u ++ p :: v) :
    M.out (run M s0 u) p = A.out (run A s0 u) p := by
  subst hw
  rw [answer_append, answer_append] at h
  have h2 := (List.append_inj h (by simp [answer_length])).2
  simp [answer] at h2
  exact h2.1

/-- 最後の桁を除く各桁の「(読む前の記憶, 1桁の問題), 次の1桁の問題」 -/
def trans (A : Machine S Q D) : S → List Q → List ((S × Q) × Q)
  | _, [] => []
  | _, [_] => []
  | c, p :: q :: w => ((c, p), q) :: trans A (A.next c p) (q :: w)

theorem trans_length (A : Machine S Q D) : ∀ (w : List Q) (c : S), (trans A c w).length = w.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: w, c => by
    have := trans_length A (q :: w) (A.next c p)
    simp only [trans, List.length_cons] at *
    omega

variable [DecidableEq S] [DecidableEq Q]

/-- `A` の (c0, p0) で次へ渡す記憶だけを `r` に変えた筆算 -/
def changeNext (A : Machine S Q D) (c0 : S) (p0 : Q) (r : S) : Machine S Q D where
  next s p := if s = c0 ∧ p = p0 then r else A.next s p
  out := A.out

theorem changeNext_answer (A : Machine S Q D) (c0 : S) (p0 : Q) (r : S) :
    ∀ (w : List Q) (c : S), (∀ e ∈ trans A c w, e.1 ≠ (c0, p0)) →
      answer (changeNext A c0 p0 r) c w = answer A c w
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: q :: w, c, h => by
    have h1 : ¬ (c = c0 ∧ p = p0) := by
      intro h2
      apply h ((c, p), q) (by simp [trans])
      simp [h2.1, h2.2]
    have h2 : (changeNext A c0 p0 r).next c p = A.next c p := by simp [changeNext, h1]
    have h3 := changeNext_answer A c0 p0 r (q :: w) (A.next c p)
      (fun e he => h e (by simp [trans]; right; exact he))
    rw [answer_cons (changeNext A c0 p0 r) c p (q :: w), answer_cons A c p (q :: w), h2, h3]
    rfl

/-- 答えだけで足りる例題では、どの場面も、最後でない桁に出てくる -/
theorem all_seen {A : Machine S Q D} {s0 : S} (hG : Good A s0) {w : List Q} (hw : EnoughByAnswer A s0 w)
    (hS : ∀ r : S, ∃ r', r' ≠ r) : ∀ t : S × Q, ∃ q, (t, q) ∈ trans A s0 w := by
  intro ⟨c0, p0⟩
  apply Classical.byContradiction
  intro hno
  have h1 : ∀ e ∈ trans A s0 w, e.1 ≠ (c0, p0) := by
    intro ⟨t, q⟩ he ht
    exact hno ⟨q, by rw [← ht]; exact he⟩
  obtain ⟨r, hrn⟩ := hS (A.next c0 p0)
  have h2 := hw (changeNext A c0 p0 r) (changeNext_answer A c0 p0 r w s0 h1)
  have h3 : ∀ u, run (changeNext A c0 p0 r) s0 u = run A s0 u := by
    intro u
    exact hG.differ p0 _ _ (out_at (A := A) (M := changeNext A c0 p0 r) (h2 (u ++ [p0])) (v := []) rfl)
  obtain ⟨u, hu⟩ := hG.reach c0
  have h4 := h3 (u ++ [p0])
  rw [run_append, run_append, h3 u, hu] at h4
  simp [run, changeNext] at h4
  exact hrn h4

/-- 記憶の名前を、1桁の問題ごとに `σ` で付けかえた筆算。`τ` は `σ` を元に戻すもの -/
def twist (A : Machine S Q D) (T : List ((S × Q) × Q)) (σ τ : Q → S → S) : Machine S Q D where
  next s p := match T.find? (fun e => decide (e.1 = (τ p s, p))) with
    | some e => σ e.2 (A.next (τ p s) p)
    | none => A.next (τ p s) p
  out s p := A.out (τ p s) p

theorem twist_answer (A : Machine S Q D) (T : List ((S × Q) × Q)) (σ τ : Q → S → S) (hτ : ∀ p r, τ p (σ p r) = r)
    (hT : ∀ t q q', (t, q) ∈ T → (t, q') ∈ T → σ q (A.next t.1 t.2) = σ q' (A.next t.1 t.2)) :
    ∀ (w : List Q) (c s : S), (∀ e ∈ trans A c w, e ∈ T) → (∀ p ∈ w.head?, s = σ p c) →
      answer (twist A T σ τ) s w = answer A c w
  | [], _, _, _, _ => rfl
  | [p], c, s, _, hs => by
    have h1 : s = σ p c := hs p (by simp)
    subst h1
    simp [answer, twist, hτ]
  | p :: q :: w, c, s, hw, hs => by
    have h1 : s = σ p c := hs p (by simp)
    have hx : τ p s = c := by rw [h1, hτ]
    have hmem : ((c, p), q) ∈ T := hw _ (by simp [trans])
    have hnext : (twist A T σ τ).next s p = σ q (A.next c p) := by
      simp only [twist, hx]
      cases h2 : T.find? (fun e => decide (e.1 = (c, p))) with
      | none =>
        have h3 := List.find?_eq_none.mp h2 _ hmem
        simp at h3
      | some e =>
        have h3 : e.1 = (c, p) := by simpa using List.find?_some h2
        have h4 : e ∈ T := List.mem_of_find?_eq_some h2
        have h5 : ((c, p), e.2) ∈ T := by rw [← h3]; exact h4
        exact hT _ _ _ h5 hmem
    have hout : (twist A T σ τ).out s p = A.out c p := by simp only [twist, hx]
    have ih := twist_answer A T σ τ hτ hT (q :: w) (A.next c p) (σ q (A.next c p))
      (fun e he => hw e (by simp [trans]; right; exact he)) (by intro p' hp'; simp at hp'; subst hp'; rfl)
    rw [answer_cons (twist A T σ τ) s p (q :: w), answer_cons A c p (q :: w), hnext, hout, ih]

omit [DecidableEq S] in
/-- 違うものを違うものへ送る付けかえは、元に戻せる -/
theorem exists_inverse {σ : S → S} (h : ∀ r r', σ r = σ r' → r = r') : ∃ τ : S → S, ∀ r, τ (σ r) = r := by
  have h1 : ∀ s, ∃ r, ∀ r', σ r' = s → r' = r := by
    intro s
    by_cases h2 : ∃ r, σ r = s
    · obtain ⟨r, hr⟩ := h2
      exact ⟨r, fun r' hr' => h _ _ (hr'.trans hr.symm)⟩
    · exact ⟨s, fun r' hr' => absurd ⟨r', hr'⟩ h2⟩
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice h1
  exact ⟨τ, fun r => (hτ (σ r) r rfl).symm⟩

/-- 答えだけで足りる例題では、名前の付けかえは「何も変えない」の1つしかない -/
theorem only_name {A : Machine S Q D} {s0 : S} (hG : Good A s0) {p0 : Q} {w : List Q}
    (hw : EnoughByAnswer A s0 (p0 :: w)) (σ : Q → S → S) (h0 : ∀ r, σ p0 r = r)
    (hσ : ∀ p r r', σ p r = σ p r' → r = r')
    (hT : ∀ t q q', (t, q) ∈ trans A s0 (p0 :: w) → (t, q') ∈ trans A s0 (p0 :: w) →
      σ q (A.next t.1 t.2) = σ q' (A.next t.1 t.2)) : ∀ p r, σ p r = r := by
  obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice fun p => exists_inverse (hσ p)
  have h1 := hw (twist A (trans A s0 (p0 :: w)) σ τ)
    (twist_answer A _ σ τ hτ hT (p0 :: w) s0 s0 (fun e he => he) (by
      intro p hp; simp at hp; subst hp; exact (h0 s0).symm))
  have h2 : ∀ p r, τ p r = r := by
    intro p r
    obtain ⟨u, hu⟩ := hG.reach r
    have h3 : ∀ q, τ q (run (twist A (trans A s0 (p0 :: w)) σ τ) s0 u) = r := by
      intro q
      have h4 := out_at (h1 (u ++ [q])) (v := []) rfl
      rw [hu] at h4
      exact hG.differ q _ _ h4
    have h5 : ∀ s, τ p0 s = s := by
      intro s
      have h6 := hτ p0 s
      rwa [h0] at h6
    have h4 := (h5 _).symm.trans (h3 p0)
    have h6 := h3 p
    rwa [h4] at h6
  intro p r
  exact (h2 p (σ p r)).symm.trans (hτ p r)

/-- つながりを1つずつまとめる。`K` は場面、`X` はまとめるもの。
    1桁進むごとに、新しい場面が1つ増えるか、グループが高々1つ減る -/
theorem merge {K X C : Type} [DecidableEq K] [DecidableEq X] (cls : X → C) (L : List X) (hL : L.Nodup) :
    ∀ T : List (K × X), (∀ e ∈ T, e.2 ∈ L) → (∀ t x y, (t, x) ∈ T → (t, y) ∈ T → cls x = cls y) →
    ∃ (S : List K) (f : X → X) (R : List X),
      (∀ e ∈ T, e.1 ∈ S) ∧ (∀ t ∈ S, ∃ x, (t, x) ∈ T) ∧
      (∀ t x y, (t, x) ∈ T → (t, y) ∈ T → f x = f y) ∧
      R.Nodup ∧ (∀ r ∈ R, f r = r) ∧ (∀ x ∈ L, f x ∈ R) ∧ (∀ x, cls (f x) = cls x) ∧
      S.length + L.length ≤ T.length + R.length := by
  intro T
  induction T with
  | nil =>
    intro _ _
    exact ⟨[], id, L, by simp, by simp, by simp, hL, by simp, by simp, by simp, by simp⟩
  | cons e T ih =>
    intro hTL hcls
    obtain ⟨t, q⟩ := e
    obtain ⟨S, f, R, h1, h2, h3, h4, h5, h7, h8, h6⟩ := ih (fun e he => hTL e (List.mem_cons_of_mem _ he))
      (fun t x y hx hy => hcls t x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy))
    by_cases ht : t ∈ S
    · obtain ⟨q0, hq0⟩ := h2 t ht
      have hq0L : q0 ∈ L := hTL _ (List.mem_cons_of_mem _ hq0)
      have hqL : q ∈ L := hTL _ (List.mem_cons_self _ _)
      have hc : cls q = cls q0 := hcls t q q0 (List.mem_cons_self _ _) (List.mem_cons_of_mem _ hq0)
      have hS1 : ∀ e ∈ (t, q) :: T, e.1 ∈ S := by
        intro e he
        rcases List.mem_cons.mp he with he | he
        · subst he; exact ht
        · exact h1 e he
      have hS2 : ∀ t' ∈ S, ∃ x, (t', x) ∈ (t, q) :: T := by
        intro t' ht'
        obtain ⟨q', hq'⟩ := h2 t' ht'
        exact ⟨q', List.mem_cons_of_mem _ hq'⟩
      by_cases huv : f q = f q0
      · refine ⟨S, f, R, hS1, hS2, ?_, h4, h5, h7, h8, ?_⟩
        · intro t' a b ha hb
          rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
          · cases ha; cases hb; rfl
          · cases ha; rw [huv]; exact h3 _ _ _ hq0 hb
          · cases hb; rw [huv]; exact h3 _ _ _ ha hq0
          · exact h3 _ _ _ ha hb
        · simp only [List.length_cons]; omega
      · refine ⟨S, fun x => if f x = f q then f q0 else f x, R.erase (f q), hS1, hS2, ?_, h4.erase _, ?_, ?_, ?_, ?_⟩
        · intro t' a b ha hb
          rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
          · cases ha; cases hb; rfl
          · cases ha
            have hb' : f b = f q0 := h3 _ _ _ hb hq0
            simp only [hb', if_true]
            split <;> rfl
          · cases hb
            have ha' : f a = f q0 := h3 _ _ _ ha hq0
            simp only [ha', if_true]
            split <;> rfl
          · have := h3 _ _ _ ha hb
            simp only [this]
        · intro r hr
          have hr' := (List.Nodup.mem_erase_iff h4).mp hr
          have hfr := h5 r hr'.2
          simp only [hfr]
          rw [if_neg hr'.1]
        · intro x hx
          show (if f x = f q then f q0 else f x) ∈ R.erase (f q)
          by_cases hxq : f x = f q
          · rw [if_pos hxq]
            exact (List.Nodup.mem_erase_iff h4).mpr ⟨Ne.symm huv, h7 q0 hq0L⟩
          · rw [if_neg hxq]
            exact (List.Nodup.mem_erase_iff h4).mpr ⟨hxq, h7 x hx⟩
        · intro x
          show cls (if f x = f q then f q0 else f x) = cls x
          by_cases hxq : f x = f q
          · rw [if_pos hxq, h8, ← hc, ← h8 q, ← hxq, h8]
          · rw [if_neg hxq, h8]
        · have h9 := List.length_erase_of_mem (h7 q hqL)
          have h10 : 0 < R.length := List.length_pos_of_mem (h7 q hqL)
          simp only [List.length_cons]; omega
    · refine ⟨t :: S, f, R, ?_, ?_, ?_, h4, h5, h7, h8, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · subst he; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (h1 e he)
      · intro t' ht'
        rcases List.mem_cons.mp ht' with ht' | ht'
        · subst ht'; exact ⟨q, List.mem_cons_self _ _⟩
        · obtain ⟨q', hq'⟩ := h2 t' ht'
          exact ⟨q', List.mem_cons_of_mem _ hq'⟩
      · intro t' a b ha hb
        rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
        · cases ha; cases hb; rfl
        · cases ha; exact absurd (h1 _ hb) ht
        · cases hb; exact absurd (h1 _ ha) ht
        · exact h3 _ _ _ ha hb
      · simp only [List.length_cons]; omega

end Machines

/-! ## 10 これより短くはできない -/

/-- 重なりのない並び `l` で、`a` と違うものの数 -/
theorem filter_ne_length {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (a : α) (ha : a ∈ l) :
    (l.filter fun b => decide (a ≠ b)).length + 1 = l.length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.nodup_cons.mp hl
    by_cases hab : a = b
    · subst hab
      have h1 : (l.filter fun b => decide (a ≠ b)) = l := by
        rw [List.filter_eq_self]
        intro c hc
        exact decide_eq_true fun h => hb (h ▸ hc)
      have h0 : decide (a ≠ a) = false := by simp
      rw [List.filter_cons, h0]
      simp only [Bool.false_eq_true, if_false, h1, List.length_cons]
    · have h1 := ih hl' ((List.mem_cons.mp ha).resolve_left hab)
      rw [List.filter_cons]
      simp only [ne_eq, hab, not_false_eq_true, decide_True, if_true, List.length_cons]
      simp only [ne_eq] at h1
      omega

/-- 数の並びの和 -/
def total : List Nat → Nat
  | [] => 0
  | a :: l => a + total l

/-- `l` から1つずつ除いて数えたものを、除き方全部で足すと、(除く前の数 − 1) 倍になる -/
theorem total_erase {α β : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (k : β → α) :
    ∀ F : List β, (∀ x ∈ F, k x ∈ l) →
    total (l.map fun a => (F.filter fun x => decide (k x ≠ a)).length) + F.length = l.length * F.length := by
  intro F
  induction F with
  | nil =>
    intro _
    have : ∀ l : List α, total (l.map fun a => (([] : List β).filter fun x => decide (k x ≠ a)).length) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, total, ih]; rfl
    rw [this]; simp
  | cons x F ih =>
    intro hF
    have h1 := ih fun y hy => hF y (List.mem_cons_of_mem _ hy)
    have h2 := filter_ne_length l hl (k x) (hF x (List.mem_cons_self _ _))
    have h3 : ∀ l : List α, total (l.map fun a => ((x :: F).filter fun x => decide (k x ≠ a)).length) =
        total (l.map fun a => (F.filter fun x => decide (k x ≠ a)).length) + (l.filter fun b => decide (k x ≠ b)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ihl =>
        simp only [List.map_cons, total]
        rw [ihl, List.filter_cons, List.filter_cons]
        by_cases h : k x = a
        · simp [h]; omega
        · simp [h]; omega
    rw [h3, List.length_cons, Nat.mul_succ]
    omega

theorem total_le (l : List Nat) (n : Nat) (h : ∀ a ∈ l, a ≤ n) : total l ≤ l.length * n := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

section Lower
variable {S Q D : Type} [DecidableEq S] [DecidableEq Q]

/-- 足りる例題から、グループの分け方を取り出す。桁が少ないほど、グループは多い -/
theorem groups_of_example {A : Machine S Q D} {s0 : S} (hG : Good A s0)
    (Ss : List S) (hSs : Ss.Nodup) (hS : ∀ r, r ∈ Ss) (Qs : List Q) (hQs : Qs.Nodup) (hQ : ∀ p, p ∈ Qs)
    (hm : 2 ≤ Ss.length) (p : Q) {w : List Q} (hw : EnoughByAnswer A s0 w) :
    ∃ (p0 : Q) (w' : List Q) (f : S × Q → S × Q) (R : List (S × Q)), w = p0 :: w' ∧ Groups f R ∧
      (∀ t q q', (t, q) ∈ trans A s0 w → (t, q') ∈ trans A s0 w →
        f (A.next t.1 t.2, q) = f (A.next t.1 t.2, q')) ∧
      2 * (Ss.length * Qs.length) + 1 ≤ w.length + R.length := by
  have hseen := all_seen hG hw (exists_ne Ss hSs hm)
  obtain ⟨p0, w', hw'⟩ : ∃ p0 w', w = p0 :: w' := by
    obtain ⟨q, hq⟩ := hseen (s0, p)
    cases w with
    | nil => simp [trans] at hq
    | cons p0 w' => exact ⟨p0, w', rfl⟩
  let T := (trans A s0 w).map fun e => (e.1, (A.next e.1.1 e.1.2, e.2))
  have hT : ∀ t x, (t, x) ∈ T → x.1 = A.next t.1 t.2 ∧ (t, x.2) ∈ trans A s0 w := by
    intro t x h
    obtain ⟨e, he, h1⟩ := List.mem_map.mp h
    have h2 : e.1 = t := congrArg Prod.fst h1
    have h3 : (A.next e.1.1 e.1.2, e.2) = x := congrArg Prod.snd h1
    subst h2; subst h3
    exact ⟨rfl, he⟩
  obtain ⟨S', f, R, h1, _, h3, h4, h5, h6, h7, h8⟩ := merge Prod.fst (product Ss Qs) (product_nodup hSs hQs) T
    (fun e _ => mem_product.mpr ⟨hS _, hQ _⟩) (fun t x y hx hy => (hT t x hx).1.trans (hT t y hy).1.symm)
  refine ⟨p0, w', f, R, hw', ⟨h4, h5, fun x => h6 x (mem_product.mpr ⟨hS _, hQ _⟩), h7⟩, ?_, ?_⟩
  · intro t q q' hq hq'
    exact h3 t _ _ (List.mem_map.mpr ⟨_, hq, rfl⟩) (List.mem_map.mpr ⟨_, hq', rfl⟩)
  · have h9 : (product Ss Qs).length ≤ S'.length := by
      apply length_le_of_subset _ _ (product_nodup hSs hQs)
      intro t _
      obtain ⟨q, hq⟩ := hseen t
      exact h1 _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
    have h10 : T.length = w.length - 1 := by
      show (List.map _ _).length = _
      rw [List.length_map, trans_length]
    have h11 : w.length = w'.length + 1 := by rw [hw']; rfl
    rw [h10] at h8
    rw [product_length] at h8 h9
    omega

/-- 足りる例題では、どの記憶の組を選んでも、グループは多すぎない -/
theorem free_lt {A : Machine S Q D} {s0 : S} (hG : Good A s0) {p0 : Q} {w : List Q}
    (hw : EnoughByAnswer A s0 (p0 :: w)) {f : S × Q → S × Q} {R : List (S × Q)} (hg : Groups f R)
    (hf : ∀ t q q', (t, q) ∈ trans A s0 (p0 :: w) → (t, q') ∈ trans A s0 (p0 :: w) →
      f (A.next t.1 t.2, q) = f (A.next t.1 t.2, q'))
    (Qs : List Q) (hQs : Qs.Nodup) (hQ : ∀ p, p ∈ Qs)
    (Ss : List S) (hSs : Ss.Nodup) {h : Nat} (hh : Ss.length = 2 * h) (i : Nat) (hi : i + 1 ≤ Qs.length) :
    (free f R p0 Ss).length < 2 ^ i + (Qs.length - 1 - i) * h := by
  apply Classical.byContradiction
  intro hc
  have hL := List.length_erase_of_mem (hQ p0)
  obtain ⟨σ, h1, h2, h3, p, r, h4⟩ := other_naming hg Ss hSs hh p0 (Qs.erase p0) (hQs.erase _)
    (fun p => by
      by_cases hp : p = p0
      · exact Or.inl hp
      · exact Or.inr ((List.mem_erase_of_ne hp).mpr (hQ p))) i (by omega) (by rw [hL]; omega)
  exact h4 (only_name hG hw σ h1 h2 (fun t q q' hq hq' => h3 _ _ _ (hf t q q' hq hq')) p r)

/-- 問題 `p0` の入っているグループは、記憶1つにつき1つしかない。残りはまだ名前の決まっていないグループ -/
theorem free_length {f : S × Q → S × Q} {R : List (S × Q)} (hg : Groups f R) (p0 : Q)
    (Ss : List S) (hS : ∀ r, r ∈ Ss) : R.length ≤ (R.filter fun ρ => !decide (f (ρ.1, p0) = ρ)).length + Ss.length := by
  have h1 := filter_length (fun ρ => decide (f (ρ.1, p0) = ρ)) R
  have h2 : ((R.filter fun ρ => decide (f (ρ.1, p0) = ρ)).map Prod.fst).length ≤ Ss.length := by
    apply length_le_of_subset
    · show List.Pairwise _ (List.map _ _)
      rw [List.pairwise_map]
      have h3 : (R.filter fun ρ => decide (f (ρ.1, p0) = ρ)).Nodup := hg.nodup.sublist (List.filter_sublist _)
      refine List.Pairwise.imp_of_mem ?_ h3
      intro a b ha hb hab h4
      have h5 := of_decide_eq_true (List.mem_filter.mp ha).2
      have h6 := of_decide_eq_true (List.mem_filter.mp hb).2
      rw [h4] at h5
      exact hab (h5.symm.trans h6)
    · intro r _; exact hS r
  rw [List.length_map] at h2
  omega

/-- **記憶の種類が偶数のとき。** 2mK＋2 ≦ 桁数 ＋ m ＋ 2^i ＋ (K−1−i)·m/2 -/
theorem lower_even {A : Machine S Q D} {s0 : S} (hG : Good A s0)
    (Ss : List S) (hSs : Ss.Nodup) (hS : ∀ r, r ∈ Ss) (Qs : List Q) (hQs : Qs.Nodup) (hQ : ∀ p, p ∈ Qs)
    {h : Nat} (hh : Ss.length = 2 * h) (h1 : 1 ≤ h) {w : List Q} (hw : EnoughByAnswer A s0 w)
    (i : Nat) (hi : i + 1 ≤ Qs.length) :
    2 * (Ss.length * Qs.length) + 2 ≤ w.length + Ss.length + (2 ^ i + (Qs.length - 1 - i) * h) := by
  obtain ⟨p, _⟩ : ∃ p, p ∈ Qs := List.exists_mem_of_length_pos (by omega)
  obtain ⟨p0, w', f, R, rfl, hg, hf, hl⟩ := groups_of_example hG Ss hSs hS Qs hQs hQ (by omega) p hw
  have h2 := free_lt hG hw hg hf Qs hQs hQ Ss hSs hh i hi
  have h3 : free f R p0 Ss = R.filter fun ρ => !decide (f (ρ.1, p0) = ρ) := by
    unfold free
    have h5 : (R.filter fun ρ => decide (ρ.1 ∈ Ss)) = R :=
      List.filter_eq_self.mpr fun ρ _ => decide_eq_true (hS ρ.1)
    rw [h5]
  rw [h3] at h2
  have h4 := free_length hg p0 Ss hS
  omega

/-- **記憶の種類が奇数のとき。** 1つずつ除いた、偶数種類の限りを、全部足す -/
theorem lower_odd {A : Machine S Q D} {s0 : S} (hG : Good A s0)
    (Ss : List S) (hSs : Ss.Nodup) (hS : ∀ r, r ∈ Ss) (Qs : List Q) (hQs : Qs.Nodup) (hQ : ∀ p, p ∈ Qs)
    {h : Nat} (hh : Ss.length = 2 * h + 1) (h1 : 1 ≤ h) {w : List Q} (hw : EnoughByAnswer A s0 w)
    (i : Nat) (hi : i + 1 ≤ Qs.length) :
    2 * h * (2 * (Ss.length * Qs.length) + 1 - (w.length + Ss.length)) ≤
      Ss.length * (2 ^ i + (Qs.length - 1 - i) * h - 1) := by
  obtain ⟨p, _⟩ : ∃ p, p ∈ Qs := List.exists_mem_of_length_pos (by omega)
  obtain ⟨p0, w', f, R, rfl, hg, hf, hl⟩ := groups_of_example hG Ss hSs hS Qs hQs hQ (by omega) p hw
  let F := R.filter fun ρ => !decide (f (ρ.1, p0) = ρ)
  -- 記憶 r を除くと偶数種類になるので、残りのグループは多すぎない
  have h2 : ∀ r ∈ Ss, (F.filter fun ρ => decide (ρ.1 ≠ r)).length ≤ 2 ^ i + (Qs.length - 1 - i) * h - 1 := by
    intro r hr
    have h3 := List.length_erase_of_mem hr
    have h4 := free_lt hG hw hg hf Qs hQs hQ (Ss.erase r) (hSs.erase _) (h := h) (by omega) i hi
    have h5 : free f R p0 (Ss.erase r) = F.filter fun ρ => decide (ρ.1 ≠ r) := by
      show List.filter _ (List.filter _ _) = List.filter _ (List.filter _ _)
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro ρ _
      have h6 : decide (ρ.1 ∈ Ss.erase r) = decide (ρ.1 ≠ r) := by
        apply decide_eq_decide.mpr
        rw [List.Nodup.mem_erase_iff hSs]
        exact ⟨fun h => h.1, fun h => ⟨h, hS _⟩⟩
      rw [h6, Bool.and_comm]
    rw [← h5]
    omega
  -- 除き方全部で足す
  have h3 := total_erase Ss hSs Prod.fst F fun ρ _ => hS ρ.1
  have h4 := total_le (Ss.map fun r => (F.filter fun ρ => decide (ρ.1 ≠ r)).length) _ (by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    exact h2 r hr)
  rw [List.length_map] at h4
  have h5 : R.length ≤ F.length + Ss.length := free_length hg p0 Ss hS
  have h6 : 2 * h * F.length + F.length = Ss.length * F.length := by
    rw [hh]; exact (Nat.succ_mul _ _).symm
  have h7 : 2 * (Ss.length * Qs.length) + 1 - ((p0 :: w').length + Ss.length) ≤ F.length := by omega
  refine Nat.le_trans (Nat.mul_le_mul_left (2 * h) h7) ?_
  omega

end Lower

/-! ## 11 付けかえが1つしかなければ、答えだけで足りる -/

section Rigid
variable {S Q D : Type}

theorem mem_trans {A : Machine S Q D} : ∀ (w : List Q) (c : S) (t : S × Q) (q : Q), (t, q) ∈ trans A c w →
    ∃ u v, w = u ++ t.2 :: q :: v ∧ run A c u = t.1
  | [], _, _, _, h => by simp [trans] at h
  | [_], _, _, _, h => by simp [trans] at h
  | a :: b :: w, c, t, q, h => by
    simp only [trans, List.mem_cons] at h
    rcases h with h | h
    · have h1 : t = (c, a) := congrArg Prod.fst h
      have h2 : q = b := congrArg Prod.snd h
      subst h1; subst h2
      exact ⟨[], w, rfl, rfl⟩
    · obtain ⟨u, v, h1, h2⟩ := mem_trans (b :: w) (A.next c a) t q h
      exact ⟨a :: u, v, by rw [h1]; rfl, h2⟩

/-- 例題 `w` で、記憶の名前の付けかえが「何も変えない」の1つしかないこと。1桁の問題 `s` の所の名前は、もとのままとする -/
def Rigid (A : Machine S Q D) (s0 : S) (w : List Q) (s : Q) : Prop :=
  ∀ σ : Q → S → S, (∀ r, σ s r = r) → (∀ p r r', σ p r = σ p r' → r = r') →
    (∀ t q q', (t, q) ∈ trans A s0 w → (t, q') ∈ trans A s0 w →
      σ q (A.next t.1 t.2) = σ q' (A.next t.1 t.2)) → ∀ p r, σ p r = r

/-- **どの場面も最後でない桁に出てきて、名前の付けかえが1つしかなければ、答えだけで足りる** -/
theorem enough_of_rigid [DecidableEq S] {A : Machine S Q D} {s0 : S} {w : List Q} {s : Q}
    (differ : ∀ p r r', A.out r p = A.out r' p → r = r')
    (Ss : List S) (hSs : Ss.Nodup) (hS : ∀ r, r ∈ Ss)
    (seen : ∀ t : S × Q, ∃ q, (t, q) ∈ trans A s0 w) (hR : Rigid A s0 w s) : EnoughByAnswer A s0 w := by
  intro M hM
  -- 問題 p の所で、本物の記憶 r にあたる、M の記憶
  have h1 : ∀ x : Q × S, ∃ d, M.out d x.1 = A.out x.2 x.1 := by
    intro ⟨p, r⟩
    obtain ⟨q, hq⟩ := seen (r, p)
    obtain ⟨u, v, hw, hu⟩ := mem_trans w s0 _ _ hq
    have h2 := out_at hM hw
    rw [hu] at h2
    exact ⟨_, h2⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  let σ : Q → S → S := fun p r => g (p, r)
  have hσ : ∀ p r, M.out (σ p r) p = A.out r p := fun p r => hg (p, r)
  have inj : ∀ p r r', σ p r = σ p r' → r = r' := by
    intro p r r' h
    exact differ p r r' (by rw [← hσ, ← hσ, h])
  have outinj : ∀ p d d', M.out d p = M.out d' p → d = d' := by
    intro p d d' h
    obtain ⟨r, _, rfl⟩ := surjective_of_injective Ss hSs (σ p) (fun _ _ => hS _) (fun r _ r' _ => inj p r r') d (hS d)
    obtain ⟨r', _, rfl⟩ := surjective_of_injective Ss hSs (σ p) (fun _ _ => hS _) (fun r _ r' _ => inj p r r') d' (hS d')
    rw [hσ, hσ] at h
    rw [differ p r r' h]
  -- どの桁でも、M の記憶は、本物の記憶の付けかえになっている
  have at_run : ∀ u p v, w = u ++ p :: v → run M s0 u = σ p (run A s0 u) := by
    intro u p v hw
    apply outinj p
    rw [out_at hM hw, hσ]
  have hnext : ∀ t q, (t, q) ∈ trans A s0 w → M.next (σ t.2 t.1) t.2 = σ q (A.next t.1 t.2) := by
    intro t q hq
    obtain ⟨u, v, hw, hu⟩ := mem_trans w s0 _ _ hq
    have h2 := at_run u t.2 (q :: v) hw
    have h3 := at_run (u ++ [t.2]) q v (by rw [hw]; simp)
    rw [run_append, run_append, hu] at h3
    rw [hu] at h2
    simp only [run] at h3
    rw [← h2]; exact h3
  -- s の所の名前にそろえる
  obtain ⟨ψ, hψ⟩ := exists_inverse (inj s)
  have hψ2 : ∀ d, σ s (ψ d) = d := by
    intro d
    obtain ⟨r, _, rfl⟩ := surjective_of_injective Ss hSs (σ s) (fun _ _ => hS _) (fun r _ r' _ => inj s r r') d (hS d)
    rw [hψ]
  have h2 := hR (fun p r => ψ (σ p r)) hψ
    (fun p r r' h => inj p r r' (by
      have h3 := congrArg (σ s) h
      simp only [hψ2] at h3
      exact h3))
    (fun t q q' hq hq' => by
      show ψ (σ q _) = ψ (σ q' _)
      rw [← hnext t q hq, ← hnext t q' hq'])
  have h3 : ∀ p r, σ p r = σ s r := by
    intro p r
    have h4 : ψ (σ p r) = r := h2 p r
    rw [← hψ2 (σ p r), h4]
  have h4 : ∀ v c, answer M (σ s c) v = answer A c v := by
    intro v
    induction v with
    | nil => intro c; rfl
    | cons p v ih =>
      intro c
      obtain ⟨q, hq⟩ := seen (c, p)
      have h5 := hnext _ _ hq
      simp only at h5
      rw [h3 p, h3 q] at h5
      rw [answer_cons, answer_cons, h5, ih, ← h3 p, hσ]
  have h5 : σ s s0 = s0 := by
    obtain ⟨q, hq⟩ := seen (s0, s)
    match w, hq, at_run with
    | [], hq, _ => simp [trans] at hq
    | p0 :: w, _, at_run =>
      rw [← h3 p0]
      exact (at_run [] p0 w rfl).symm
  intro v
  have h6 := h4 v s0
  rwa [h5] at h6

end Rigid

/-! ## 12 付けかえが1つしかないことを、場合分けで調べる -/

/-- 問題の集まり `ps` を表す2進数。右から p×m 番目(0 から数える)のけたが 1 なら、問題 p が入っている -/
def mask (m : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => mask m ps ||| 1 <<< (p * m)

/-- `n` より小さい数のどれでも成り立つか -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

/-- `gs` は、まだ名前の決まっていないグループ(記憶, 問題の並び)を、調べる順に並べたもの。
    `used` は、どの問題でどの名前を使ったかの表。問題 p で名前 v を使うと、右から p×m＋v 番目のけたが 1 になる。
    `same` は、ここまでの名前が全部もとのままかどうか。
    どう名前を付けても、行きづまるか、もとのままになるなら true -/
def search (m s : Nat) : List (Nat × List Nat) → Nat → Bool → Bool
  | [], _, same => same
  | g :: gs, used, same =>
    if g.2.contains s then search m s gs (used ||| mask m g.2 <<< g.1) same
    else allBelow m fun v => used &&& mask m g.2 <<< v != 0 ||
      search m s gs (used ||| mask m g.2 <<< v) (same && v == g.1)

theorem allBelow_iff {n : Nat} {f : Nat → Bool} : allBelow n f = true ↔ ∀ v, v < n → f v = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ v hv
      by_cases h : v = n
      · rw [h]; exact h1
      · exact h2 v (by omega)
    · intro h
      exact ⟨h n (by omega), fun v hv => h v (by omega)⟩

theorem mask_testBit {m i : Nat} : ∀ {ps : List Nat}, (mask m ps).testBit i = true → ∃ p ∈ ps, i = p * m := by
  intro ps
  induction ps with
  | nil => intro h; simp [mask] at h
  | cons p ps ih =>
    intro h
    simp only [mask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, hq, hi⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hi⟩
    · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
      exact ⟨p, List.mem_cons_self _ _, (of_decide_eq_true h).symm⟩

theorem shifted_testBit {m i v : Nat} {ps : List Nat} (h : (mask m ps <<< v).testBit i = true) :
    ∃ p ∈ ps, i = p * m + v := by
  rw [Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, hi⟩ := mask_testBit h.2
  exact ⟨p, hp, by omega⟩

/-- 問題と名前は、けたの位置から1通りに決まる -/
theorem cell_eq {m p q v u : Nat} (hv : v < m) (hu : u < m) (h : p * m + v = q * m + u) : p = q ∧ v = u := by
  have h1 : (p * m + v) / m = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
  have h2 : (q * m + u) / m = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
  have h3 : p = q := by rw [← h1, ← h2, h]
  subst h3
  exact ⟨rfl, by omega⟩

/-- 2つのグループは、記憶が違うか、同じ問題を含まない -/
def Apart (g g' : Nat × List Nat) : Prop := g.1 = g'.1 → ∀ p ∈ g.2, p ∉ g'.2

/-- `name p r` は、問題 `p` の所での記憶 `r` の名前。`search` が true なら、名前は全部もとのまま -/
theorem search_sound {m s : Nat} (name : Nat → Nat → Nat) (hs : ∀ r, r < m → name s r = r) :
    ∀ (gs : List (Nat × List Nat)) (used : Nat) (same : Bool), search m s gs used same = true →
    (∀ g ∈ gs, g.1 < m) →
    (∀ g ∈ gs, ∀ p ∈ g.2, ∀ r r', r < m → r' < m → name p r = name p r' → r = r') →
    (∀ g ∈ gs, ∃ v, v < m ∧ ∀ p ∈ g.2, name p g.1 = v) →
    gs.Pairwise Apart →
    (∀ p v, v < m → used.testBit (p * m + v) = true → ∃ r, r < m ∧ name p r = v ∧ ∀ g ∈ gs, g.1 = r → p ∉ g.2) →
    same = true ∧ ∀ g ∈ gs, ∀ p ∈ g.2, name p g.1 = g.1 := by
  intro gs
  induction gs with
  | nil => intro used same h _ _ _ _ _; exact ⟨h, by simp⟩
  | cons g gs ih =>
    intro used same h hr hinj hv hap hused
    obtain ⟨v, hvm, hvp⟩ := hv g (List.mem_cons_self _ _)
    have hgm := hr g (List.mem_cons_self _ _)
    have hap' := List.pairwise_cons.mp hap
    -- g に名前 v を付けたあとの表
    have hused' : ∀ p u, u < m → (used ||| mask m g.2 <<< v).testBit (p * m + u) = true →
        ∃ r, r < m ∧ name p r = u ∧ ∀ g' ∈ gs, g'.1 = r → p ∉ g'.2 := by
      intro p u hu hb
      rw [Nat.testBit_or, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · obtain ⟨r, h1, h2, h3⟩ := hused p u hu hb
        exact ⟨r, h1, h2, fun g' hg' => h3 g' (List.mem_cons_of_mem _ hg')⟩
      · obtain ⟨q, hq, h1⟩ := shifted_testBit hb
        obtain ⟨h2, h3⟩ := cell_eq hu hvm h1
        subst h2; subst h3
        exact ⟨g.1, hgm, hvp p hq, fun g' hg' h4 => hap'.1 g' hg' h4.symm p hq⟩
    have next : ∀ same', search m s gs (used ||| mask m g.2 <<< v) same' = true →
        same' = true ∧ ∀ g' ∈ gs, ∀ p ∈ g'.2, name p g'.1 = g'.1 := fun same' h1 =>
      ih _ same' h1 (fun g' hg' => hr g' (List.mem_cons_of_mem _ hg')) (fun g' hg' => hinj g' (List.mem_cons_of_mem _ hg'))
        (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg')) hap'.2 hused'
    simp only [search] at h
    by_cases hc : g.2.contains s = true
    · rw [if_pos hc] at h
      have hsg : s ∈ g.2 := by simpa using hc
      have hvg : v = g.1 := by rw [← hvp s hsg, hs g.1 hgm]
      obtain ⟨h1, h2⟩ := next same (by rw [hvg]; exact h)
      refine ⟨h1, fun g' hg' => ?_⟩
      rcases List.mem_cons.mp hg' with h3 | h3
      · subst h3; intro p hp; rw [hvp p hp, hvg]
      · exact h2 g' h3
    · rw [if_neg hc] at h
      have h1 := allBelow_iff.mp h v hvm
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exfalso
        have h2 : used &&& mask m g.2 <<< v ≠ 0 := by simpa using h1
        apply h2
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.zero_testBit]
        apply Bool.eq_false_iff.mpr
        intro h3
        rw [Nat.testBit_and, Bool.and_eq_true] at h3
        obtain ⟨p, hp, h4⟩ := shifted_testBit h3.2
        have h5 := h3.1
        rw [h4] at h5
        obtain ⟨r, h6, h7, h8⟩ := hused p v hvm h5
        have h9 := hinj g (List.mem_cons_self _ _) p hp r g.1 h6 hgm (by rw [h7, hvp p hp])
        exact h8 g (List.mem_cons_self _ _) h9.symm hp
      · obtain ⟨h2, h3⟩ := next _ h1
        rw [Bool.and_eq_true] at h2
        have hvg : v = g.1 := by simpa using h2.2
        refine ⟨h2.1, fun g' hg' => ?_⟩
        rcases List.mem_cons.mp hg' with h4 | h4
        · subst h4; intro p hp; rw [hvp p hp, hvg]
        · exact h3 g' h4

/-- 例題の、最後でない桁1つ1つ。(場面の番号, 次へ渡す記憶, 次の問題) -/
def codes {m K : Nat} {D : Type} (A : Machine (Fin m) (Fin K) D) (c : Fin m) (w : List (Fin K)) : List (Nat × Nat × Nat) :=
  (trans A c w).map fun e => (e.1.1.val * K + e.1.2.val, (A.next e.1.1 e.1.2).val, e.2.val)

/-- 記憶 `r` の問題 `q` が、`done` のどれかと、同じ場面のすぐ次に来ているか -/
def linked (T : List (Nat × Nat × Nat)) (r : Nat) (done : List Nat) (q : Nat) : Bool :=
  T.any fun e => e.2.1 == r && done.contains e.2.2 &&
    T.any fun e' => e'.1 == e.1 && e'.2.1 == r && e'.2.2 == q

/-- 問題の並びが、前から順につながっているか -/
def connected (T : List (Nat × Nat × Nat)) (r : Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | done, q :: qs => linked T r done q && connected T r (q :: done) qs

def apart : List (Nat × List Nat) → Bool
  | [] => true
  | g :: gs => gs.all (fun g' => g.1 != g'.1 || g.2.all fun p => !g'.2.contains p) && apart gs

/-- 例題が足りることの検査。`gs` はグループを調べる順に並べたもの、`s` は名前をそろえる問題 -/
def check (m K s : Nat) (T : List (Nat × Nat × Nat)) (gs : List (Nat × List Nat)) : Bool :=
  allBelow (m * K) (fun t => T.any fun e => e.1 == t) &&
  gs.all (fun g => decide (g.1 < m) && g.2.all (fun p => decide (p < K)) &&
    match g.2 with
    | [] => false
    | p :: ps => connected T g.1 [p] ps) &&
  apart gs &&
  allBelow m (fun r => allBelow K fun p => gs.any fun g => g.1 == r && g.2.contains p) &&
  search m s gs 0 true

theorem connected_sound {T : List (Nat × Nat × Nat)} {r : Nat} (name : Nat → Nat → Nat)
    (hT : ∀ e ∈ T, ∀ e' ∈ T, e.1 = e'.1 → name e.2.2 e.2.1 = name e'.2.2 e'.2.1) (v : Nat) :
    ∀ (qs done : List Nat), connected T r done qs = true → (∀ p ∈ done, name p r = v) → ∀ p ∈ qs, name p r = v := by
  intro qs
  induction qs with
  | nil => intro _ _ _ p hp; simp at hp
  | cons q qs ih =>
    intro done h hd
    simp only [connected, Bool.and_eq_true] at h
    have h1 : name q r = v := by
      have h2 := h.1
      unfold linked at h2
      obtain ⟨e, he, h3⟩ := List.any_eq_true.mp h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨⟨h4, h5⟩, h6⟩ := h3
      obtain ⟨e', he', h7⟩ := List.any_eq_true.mp h6
      simp only [Bool.and_eq_true, beq_iff_eq] at h7
      obtain ⟨⟨h8, h9⟩, h10⟩ := h7
      have h11 := hT e he e' he' h8.symm
      rw [h4, h9, h10] at h11
      rw [← h11]
      exact hd _ (by simpa using h5)
    intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact h1
    · refine ih (q :: done) h.2 ?_ p hp
      intro p' hp'
      rcases List.mem_cons.mp hp' with hp' | hp'
      · rw [hp']; exact h1
      · exact hd p' hp'

theorem apart_sound : ∀ {gs : List (Nat × List Nat)}, apart gs = true → gs.Pairwise Apart
  | [], _ => List.Pairwise.nil
  | g :: gs, h => by
    simp only [apart, Bool.and_eq_true] at h
    refine List.pairwise_cons.mpr ⟨?_, apart_sound h.2⟩
    intro g' hg' he p hp
    have h1 := List.all_eq_true.mp h.1 g' hg'
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · rw [he] at h1; simp at h1
    · have h2 := List.all_eq_true.mp h1 p hp
      simpa using h2

/-- **検査に通れば、答えだけで足りる** -/
theorem enough_of_check {m K : Nat} {D : Type} (A : Machine (Fin m) (Fin K) D) (s0 : Fin m) (w : List (Fin K))
    (differ : ∀ p r r', A.out r p = A.out r' p → r = r') (Ss : List (Fin m)) (hSs : Ss.Nodup) (hS : ∀ r, r ∈ Ss)
    (s : Fin K) (gs : List (Nat × List Nat)) (h : check m K s.val (codes A s0 w) gs = true) :
    EnoughByAnswer A s0 w := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have mem_codes : ∀ e, e ∈ codes A s0 w → ∃ t q, (t, q) ∈ trans A s0 w ∧
      e = (t.1.val * K + t.2.val, (A.next t.1 t.2).val, q.val) := by
    intro e he
    obtain ⟨⟨t, q⟩, h6, h7⟩ := List.mem_map.mp he
    exact ⟨t, q, h6, h7.symm⟩
  refine enough_of_rigid (s := s) differ Ss hSs hS ?_ ?_
  · intro t
    have h6 := allBelow_iff.mp h1 (t.1.val * K + t.2.val) (by
      have h7 := Nat.mul_le_mul_right K (Nat.succ_le_of_lt t.1.isLt)
      have h8 := t.2.isLt
      rw [Nat.succ_mul] at h7
      omega)
    obtain ⟨e, he, h7⟩ := List.any_eq_true.mp h6
    obtain ⟨t', q, h8, h9⟩ := mem_codes e he
    have h10 : t'.1.val * K + t'.2.val = t.1.val * K + t.2.val := by
      have := beq_iff_eq.mp h7
      rw [h9] at this
      exact this
    obtain ⟨h11, h12⟩ := cell_eq t'.2.isLt t.2.isLt h10
    refine ⟨q, ?_⟩
    have h13 : t' = t := Prod.ext (Fin.ext h11) (Fin.ext h12)
    rw [← h13]; exact h8
  · intro σ hσs hσ hσT
    let name : Nat → Nat → Nat := fun p r => if h : p < K ∧ r < m then (σ ⟨p, h.1⟩ ⟨r, h.2⟩).val else 0
    have hname : ∀ (p : Fin K) (r : Fin m), name p.val r.val = (σ p r).val := by
      intro p r
      show (if h : p.val < K ∧ r.val < m then _ else _) = _
      rw [dif_pos ⟨p.isLt, r.isLt⟩]
    have hT : ∀ e ∈ codes A s0 w, ∀ e' ∈ codes A s0 w, e.1 = e'.1 → name e.2.2 e.2.1 = name e'.2.2 e'.2.1 := by
      intro e he e' he' heq
      obtain ⟨t, q, h6, rfl⟩ := mem_codes e he
      obtain ⟨t', q', h7, rfl⟩ := mem_codes e' he'
      obtain ⟨h8, h9⟩ := cell_eq t.2.isLt t'.2.isLt heq
      have h10 : t = t' := Prod.ext (Fin.ext h8) (Fin.ext h9)
      subst h10
      show name q.val (A.next t.1 t.2).val = name q'.val (A.next t.1 t.2).val
      rw [hname, hname, hσT t q q' h6 h7]
    have hgs : ∀ g ∈ gs, g.1 < m ∧ (∀ p ∈ g.2, p < K) ∧ ∃ v, v < m ∧ ∀ p ∈ g.2, name p g.1 = v := by
      intro g hg
      have h6 := List.all_eq_true.mp h2 g hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      obtain ⟨⟨h7, h8⟩, h9⟩ := h6
      have h10 : ∀ p ∈ g.2, p < K := fun p hp => of_decide_eq_true (List.all_eq_true.mp h8 p hp)
      refine ⟨h7, h10, ?_⟩
      match hg2 : g.2 with
      | [] => rw [hg2] at h9; simp at h9
      | p :: ps =>
        rw [hg2] at h9 h10
        have hp := h10 p (List.mem_cons_self _ _)
        refine ⟨name p g.1, ?_, ?_⟩
        · have := hname ⟨p, hp⟩ ⟨g.1, h7⟩
          simp only at this
          rw [this]; exact (σ _ _).isLt
        · intro q hq
          rcases List.mem_cons.mp hq with hq | hq
          · rw [hq]
          · exact connected_sound name hT _ ps [p] h9 (by simp) q hq
    have h6 := search_sound name (fun r hr => by
        have := hname s ⟨r, hr⟩
        simp only at this
        rw [this, hσs]) gs 0 true h5 (fun g hg => (hgs g hg).1)
      (fun g hg p hp r r' hr hr' hrr => by
        have hpK := (hgs g hg).2.1 p hp
        have e1 := hname ⟨p, hpK⟩ ⟨r, hr⟩
        have e2 := hname ⟨p, hpK⟩ ⟨r', hr'⟩
        simp only at e1 e2
        rw [e1, e2] at hrr
        exact congrArg Fin.val (hσ _ _ _ (Fin.ext hrr)))
      (fun g hg => (hgs g hg).2.2) (apart_sound h3)
      (fun p v _ hb => by rw [Nat.zero_testBit] at hb; simp at hb)
    intro p r
    have h7 := allBelow_iff.mp (allBelow_iff.mp h4 r.val r.isLt) p.val p.isLt
    obtain ⟨g, hg, h8⟩ := List.any_eq_true.mp h7
    simp only [Bool.and_eq_true, beq_iff_eq] at h8
    have h9 := h6.2 g hg p.val (by simpa using h8.2)
    rw [h8.1, hname] at h9
    exact Fin.ext h9

/-! ## 13 途中式つきの例題 -/

section WithWorking
variable {S Q D : Type} [DecidableEq S] [DecidableEq Q]

/-- 各桁の「(読む前の記憶, 1桁の問題)」 -/
def visits (A : Machine S Q D) : S → List Q → List (S × Q)
  | _, [] => []
  | c, p :: w => (c, p) :: visits A (A.next c p) w

omit [DecidableEq S] [DecidableEq Q] in
theorem visits_length (A : Machine S Q D) : ∀ (w : List Q) (c : S), (visits A c w).length = w.length
  | [], _ => rfl
  | p :: w, c => by simp [visits, visits_length A w]

/-- `A` の (c0, p0) で書く答えだけを `d` に変えた筆算 -/
def changeOut (A : Machine S Q D) (c0 : S) (p0 : Q) (d : D) : Machine S Q D where
  next := A.next
  out s p := if s = c0 ∧ p = p0 then d else A.out s p

theorem changeOut_same (A : Machine S Q D) (c0 : S) (p0 : Q) (d : D) : ∀ (w : List Q) (c : S), (c0, p0) ∉ visits A c w →
    answer (changeOut A c0 p0 d) c w = answer A c w ∧ working (changeOut A c0 p0 d) c w = working A c w
  | [], _, _ => ⟨rfl, rfl⟩
  | p :: w, c, h => by
    simp [visits] at h
    have h1 : ¬ (c = c0 ∧ p = p0) := fun h2 => h.1 h2.1.symm h2.2.symm
    have h2 := changeOut_same A c0 p0 d w (A.next c p) h.2
    constructor
    · show (changeOut A c0 p0 d).out c p :: answer (changeOut A c0 p0 d) (A.next c p) w = _
      rw [h2.1]
      simp [changeOut, h1, answer]
    · show A.next c p :: working (changeOut A c0 p0 d) (A.next c p) w = _
      rw [h2.2]
      rfl

/-- 途中式つきで足りる例題は、どれも (記憶の種類)×(1桁の問題の種類) 桁以上ある -/
theorem working_lower {A : Machine S Q D} {s0 : S} (hG : Good A s0)
    (Ss : List S) (hSs : Ss.Nodup) (Qs : List Q) (hQs : Qs.Nodup) (hm : 2 ≤ Ss.length)
    {w : List Q} (hw : EnoughWithWorking A s0 w) : Ss.length * Qs.length ≤ w.length := by
  rw [← product_length, ← visits_length A w s0]
  apply length_le_of_subset _ _ (product_nodup hSs hQs)
  intro ⟨c0, p0⟩ _
  apply Classical.byContradiction
  intro hno
  obtain ⟨r, hr⟩ := exists_ne Ss hSs hm c0
  have h1 := changeOut_same A c0 p0 (A.out r p0) w s0 hno
  have h2 := hw _ h1.1 h1.2
  have h3 : ∀ u s, run (changeOut A c0 p0 (A.out r p0)) s u = run A s u := by
    intro u
    induction u with
    | nil => intro s; rfl
    | cons _ _ ih => intro s; exact ih _
  obtain ⟨u, hu⟩ := hG.reach c0
  have h4 := out_at (h2 (u ++ [p0])) (v := []) rfl
  rw [h3, hu] at h4
  simp [changeOut] at h4
  exact hr (hG.differ p0 _ _ h4)

omit [DecidableEq S] [DecidableEq Q] in
/-- どの場面も1回は出てくるなら、途中式つきで足りる -/
theorem working_enough {A : Machine S Q D} {s0 : S} {w : List Q} (h : ∀ t : S × Q, t ∈ visits A s0 w) :
    EnoughWithWorking A s0 w := by
  intro M hM hW
  have key : ∀ (w : List Q) (c : S), answer M c w = answer A c w → working M c w = working A c w →
      ∀ t ∈ visits A c w, M.out t.1 t.2 = A.out t.1 t.2 ∧ M.next t.1 t.2 = A.next t.1 t.2 := by
    intro w
    induction w with
    | nil => intro c _ _ t ht; simp [visits] at ht
    | cons p w ih =>
      intro c ha hk t ht
      simp only [answer, working, List.cons.injEq] at ha hk
      rcases List.mem_cons.mp ht with ht | ht
      · subst ht; exact ⟨ha.1, hk.1⟩
      · have ha2 := ha.2
        have hk2 := hk.2
        rw [hk.1] at ha2 hk2
        exact ih _ ha2 hk2 t ht
  have hall := key w s0 hM hW
  intro v
  have h1 : ∀ v c, answer M c v = answer A c v := by
    intro v
    induction v with
    | nil => intro c; rfl
    | cons p v ih =>
      intro c
      have h2 := hall _ (h (c, p))
      rw [answer_cons, answer_cons, h2.1, h2.2, ih]
  exact h1 v s0

end WithWorking

/-! ## 14 かけ算の筆算と、例題 -/

/-- 0 から n−1 まで -/
def digits : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (digits n).map Fin.succ

theorem digits_length : ∀ n, (digits n).length = n
  | 0 => rfl
  | n + 1 => by simp [digits, digits_length n]

theorem mem_digits : ∀ n (a : Fin n), a ∈ digits n
  | 0, a => a.elim0
  | n + 1, a => by
    cases a using Fin.cases with
    | zero => simp [digits]
    | succ i => simp only [digits, List.mem_cons, List.mem_map]; exact Or.inr ⟨i, mem_digits n i, rfl⟩

theorem digits_nodup : ∀ n, (digits n).Nodup
  | 0 => by simp [digits]
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i hi
    · exact List.Pairwise.map _ (fun a b hab h1 => hab (Fin.succ_inj.mp h1)) (digits_nodup n)

/-- 上の筆算は、本当のかけ算になっている -/
theorem times_correct (b j : Nat) (hj : 0 < j) (hjb : j ≤ b) : ∀ (w : List (Fin b)) (c : Fin j),
    value (answer (times b j hj hjb) c w) + b ^ w.length * (run (times b j hj hjb) c w).val = j * value w + c.val
  | [], c => by simp [answer, run, value]
  | d :: w, c => by
    have ih := times_correct b j hj hjb w ((times b j hj hjb).next c d)
    simp only [answer, run, value, List.length_cons]
    have h1 : ((times b j hj hjb).out c d).val + b * ((times b j hj hjb).next c d).val = j * d.val + c.val :=
      Nat.mod_add_div _ _
    have h2 : b ^ (w.length + 1) * (run (times b j hj hjb) ((times b j hj hjb).next c d) w).val =
        b * (b ^ w.length * (run (times b j hj hjb) ((times b j hj hjb).next c d) w).val) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ w.length) b, Nat.mul_assoc]
    rw [h2]
    have h3 := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add] at h3
    rw [Nat.mul_add, ← Nat.mul_left_comm b j (value w)]
    omega

theorem times_good (b j : Nat) (hj : 0 < j) (hjb : j ≤ b) : Good (times b j hj hjb) ⟨0, hj⟩ where
  differ p r r' h := by
    have h1 : (j * p.val + r.val) % b = (j * p.val + r'.val) % b := congrArg Fin.val h
    have h2 := Nat.mod_add_div (j * p.val + r.val) b
    have h3 := Nat.mod_add_div (j * p.val + r'.val) b
    rw [h1] at h2
    have h4 := r.isLt
    have h5 := r'.isLt
    apply Fin.ext
    rcases Nat.lt_trichotomy ((j * p.val + r.val) / b) ((j * p.val + r'.val) / b) with h6 | h6 | h6
    · have h7 := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h6)
      rw [Nat.mul_succ] at h7
      omega
    · rw [h6] at h2; omega
    · have h7 := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h6)
      rw [Nat.mul_succ] at h7
      omega
  reach r := by
    -- 数字 ⌈r×b÷j⌉ を1つ読めば、繰り上がりが r になる
    have h1 := Nat.div_add_mod (r.val * b + (j - 1)) j
    have h2 := Nat.mod_lt (r.val * b + (j - 1)) hj
    generalize (r.val * b + (j - 1)) / j = d at h1
    generalize (r.val * b + (j - 1)) % j = e at h1 h2
    have h3 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at h3
    have h4 : d < b := by
      apply Classical.byContradiction
      intro h5
      have h6 := Nat.mul_le_mul_left j (Nat.le_of_not_lt h5)
      omega
    refine ⟨[⟨d, h4⟩], Fin.ext ?_⟩
    show (j * d + 0) / b = r.val
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.succ_mul]; omega

/-- `N` の下 `n` 桁を、b進の数字とみて、右端の桁から並べる。b進の数を、10進の数と同じ見た目で書けるようにしたもの -/
def digitsOf (b : Nat) (hb : 0 < b) : Nat → Nat → List (Fin b)
  | 0, _ => []
  | n + 1, N => ⟨N % 10 % b, Nat.mod_lt _ hb⟩ :: digitsOf b hb n (N / 10)

theorem digitsOf_length (b : Nat) (hb : 0 < b) : ∀ n N, (digitsOf b hb n N).length = n
  | 0, _ => rfl
  | n + 1, N => by simp [digitsOf, digitsOf_length b hb n]

/-- 途中式つきの例題のかけられる数。下 10×j 桁を使う -/
def workingExample : Nat → Nat
  | 2 => 1234051627384567899
  | 3 => 12304152345660718273849567899
  | 4 => 120314051623425364567081772839485967899
  | 5 => 1021233041425345506162736475677081829384958697899
  | 6 => 10212330405160714252343545661727637480856781928394958697899
  | 7 => 102031405061223314425345516263647071827374856576780918829394859697899
  | 8 => 1020304051213141523262435344560716273654708182756637748586780919288394959697899
  | 9 => 10122031233041423440515253455061626364566071727374756770818283848586788091929394959697899
  | _ => 0

/-- b進の ×j で、答えだけで足りる最短の桁数。並びは ×2 から順 -/
def answerDigits (b j : Nat) : Nat :=
  let row := match b with
    | 3 => [9]
    | 4 => [12, 18]
    | 5 => [15, 22, 30]
    | 6 => [18, 27, 36, 45]
    | 7 => [21, 31, 42, 53, 64]
    | 8 => [24, 36, 48, 60, 73, 85]
    | 9 => [27, 40, 54, 68, 82, 96, 110]
    | 10 => [30, 45, 60, 75, 91, 106, 122, 138]
    | _ => []
  row.getD (j - 2) 0

/-- 途中式つきの例題に、どの場面も出てくるか -/
def checkWorking (j : Nat) (hj : 0 < j) (hjb : j ≤ 10) : Bool :=
  let V := (visits (times 10 j hj hjb) ⟨0, hj⟩ (digitsOf 10 (by decide) (10 * j) (workingExample j))).map fun t => t.1.val * 10 + t.2.val
  allBelow (j * 10) fun t => V.any fun x => x == t

theorem checkWorking_sound {j : Nat} {hj : 0 < j} {hjb : j ≤ 10} (h : checkWorking j hj hjb = true) :
    EnoughWithWorking (times 10 j hj hjb) ⟨0, hj⟩ (digitsOf 10 (by decide) (10 * j) (workingExample j)) := by
  apply working_enough
  intro t
  have h1 := allBelow_iff.mp h (t.1.val * 10 + t.2.val) (by have := t.1.isLt; have := t.2.isLt; omega)
  obtain ⟨x, hx, h2⟩ := List.any_eq_true.mp h1
  obtain ⟨t', ht', h3⟩ := List.mem_map.mp hx
  have h4 : t'.1.val * 10 + t'.2.val = t.1.val * 10 + t.2.val := by rw [h3]; exact beq_iff_eq.mp h2
  obtain ⟨h5, h6⟩ := cell_eq t'.2.isLt t.2.isLt h4
  rw [← show t' = t from Prod.ext (Fin.ext h5) (Fin.ext h6)]
  exact ht'

set_option maxRecDepth 100000

theorem working2 : checkWorking 2 (by decide) (by decide) = true := by decide
theorem working3 : checkWorking 3 (by decide) (by decide) = true := by decide
theorem working4 : checkWorking 4 (by decide) (by decide) = true := by decide
theorem working5 : checkWorking 5 (by decide) (by decide) = true := by decide
theorem working6 : checkWorking 6 (by decide) (by decide) = true := by decide
theorem working7 : checkWorking 7 (by decide) (by decide) = true := by decide
theorem working8 : checkWorking 8 (by decide) (by decide) = true := by decide
theorem working9 : checkWorking 9 (by decide) (by decide) = true := by decide

/-! ## 15 結論 -/

/-- **b進で ×j(j は偶数)。答えだけの例題が足りるなら、桁数は 2jb＋2−j−2^i−(b−1−i)·j/2 以上。** -/
theorem times_lower_even (b j h : Nat) (hj : 0 < j) (hjb : j ≤ b) (hjh : j = 2 * h) (i : Nat) (hi : i < b)
    (w : List (Fin b)) (hw : EnoughByAnswer (times b j hj hjb) ⟨0, hj⟩ w) :
    2 * (j * b) + 2 ≤ w.length + j + (2 ^ i + (b - 1 - i) * h) := by
  have h1 := lower_even (times_good b j hj hjb) (digits j) (digits_nodup j) (mem_digits j) (digits b) (digits_nodup b)
    (mem_digits b) (h := h) (by rw [digits_length]; exact hjh) (by omega) hw i (by rw [digits_length]; omega)
  rwa [digits_length, digits_length] at h1

/-- **b進で ×j(j は奇数)。** -/
theorem times_lower_odd (b j h : Nat) (hj : 0 < j) (hjb : j ≤ b) (hjh : j = 2 * h + 1) (hh : 1 ≤ h) (i : Nat) (hi : i < b)
    (w : List (Fin b)) (hw : EnoughByAnswer (times b j hj hjb) ⟨0, hj⟩ w) :
    2 * h * (2 * (j * b) + 1 - (w.length + j)) ≤ j * (2 ^ i + (b - 1 - i) * h - 1) := by
  have h1 := lower_odd (times_good b j hj hjb) (digits j) (digits_nodup j) (mem_digits j) (digits b) (digits_nodup b)
    (mem_digits b) (h := h) (by rw [digits_length]; exact hjh) hh hw i (by rw [digits_length]; omega)
  rwa [digits_length, digits_length] at h1

/-- **10進の ×2 から ×9 まで。途中式つきなら、ちょうど 10×j 桁。** -/
theorem with_working (j : Nat) (h2 : 2 ≤ j) (h9 : j ≤ 9) :
    Shortest (EnoughWithWorking (times 10 j (by omega) (by omega)) ⟨0, by omega⟩) (10 * j) := by
  refine ⟨fun w hw => ?_, digitsOf 10 (by decide) (10 * j) (workingExample j), digitsOf_length _ _ _ _, ?_⟩
  · have h1 := working_lower (times_good 10 j (by omega) (by omega)) (digits j) (digits_nodup j) (digits 10)
      (digits_nodup 10) (by rw [digits_length]; exact h2) hw
    rw [digits_length, digits_length] at h1
    omega
  · apply checkWorking_sound
    have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact working2
    · exact working3
    · exact working4
    · exact working5
    · exact working6
    · exact working7
    · exact working8
    · exact working9

/-- 答えだけの例題が足りることの検査。例題は `N` の下 `n` 桁(b進の数字)。`s` は名前をそろえる数字。
    `gs` は (記憶, その記憶のグループの1つに入っている数字) を、名前を決めていく順に並べたもの -/
def checkAnswer (b j : Nat) (hj : 0 < j) (hjb : j ≤ b) (s n N : Nat) (gs : List (Nat × List Nat)) : Bool :=
  check j b s (codes (times b j hj hjb) ⟨0, hj⟩ (digitsOf b (by omega) n N)) gs

theorem checkAnswer_sound {b j : Nat} {hj : 0 < j} {hjb : j ≤ b} {s n N : Nat} (hs : s < b) {gs : List (Nat × List Nat)}
    (h : checkAnswer b j hj hjb s n N gs = true) : ∃ w, w.length = n ∧ EnoughByAnswer (times b j hj hjb) ⟨0, hj⟩ w :=
  ⟨digitsOf b (by omega) n N, digitsOf_length _ _ _ _,
    enough_of_check (times b j hj hjb) ⟨0, hj⟩ _ (times_good b j hj hjb).differ (digits j) (digits_nodup j)
      (mem_digits j) ⟨s, hs⟩ gs h⟩

theorem shortest_3_2 : Shortest (EnoughByAnswer (times 3 2 (by decide) (by decide)) ⟨0, by decide⟩) 9 :=
  ⟨fun w hw => by have := times_lower_even 3 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 1) (n := 9) (by decide)
      (N := 1220100)
      (gs := [
        (0, [0, 1, 2]), (1, [1]), (1, [0]), (1, [2])]) (by decide)⟩

theorem shortest_4_2 : Shortest (EnoughByAnswer (times 4 2 (by decide) (by decide)) ⟨0, by decide⟩) 12 :=
  ⟨fun w hw => by have := times_lower_even 4 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 12) (by decide)
      (N := 2330120100)
      (gs := [
        (0, [0, 1, 2, 3]), (1, [0]), (1, [2]), (1, [1]), (1, [3])]) (by decide)⟩

theorem shortest_4_3 : Shortest (EnoughByAnswer (times 4 3 (by decide) (by decide)) ⟨0, by decide⟩) 18 :=
  ⟨fun w hw => by have := times_lower_odd 4 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 18) (by decide)
      (N := 3233221133002210)
      (gs := [
        (0, [0]), (1, [0, 2, 3]), (2, [0, 1, 2]), (0, [1, 3]), (2, [3]), (1, [1]), (0, [2])]) (by decide)⟩

theorem shortest_5_2 : Shortest (EnoughByAnswer (times 5 2 (by decide) (by decide)) ⟨0, by decide⟩) 15 :=
  ⟨fun w hw => by have := times_lower_even 5 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 15) (by decide)
      (N := 2344013020100)
      (gs := [
        (0, [0, 1, 2, 3, 4]), (1, [0]), (1, [1]), (1, [2]), (1, [3]), (1, [4])]) (by decide)⟩

theorem shortest_5_3 : Shortest (EnoughByAnswer (times 5 3 (by decide) (by decide)) ⟨0, by decide⟩) 22 :=
  ⟨fun w hw => by have := times_lower_odd 5 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 22) (by decide)
      (N := 2113443240231310300442)
      (gs := [
        (0, [0]), (1, [0, 1, 2]), (2, [0, 3, 4]), (0, [1, 4]), (1, [4]), (0, [2, 3]), (2, [2]), (1, [3]),
        (2, [1])]) (by decide)⟩

theorem shortest_5_4 : Shortest (EnoughByAnswer (times 5 4 (by decide) (by decide)) ⟨0, by decide⟩) 30 :=
  ⟨fun w hw => by have := times_lower_even 5 4 2 (by decide) (by decide) rfl 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 30) (by decide)
      (N := 203432231032120122343421411002)
      (gs := [
        (0, [0, 2]), (1, [0, 1]), (2, [0]), (3, [0, 2, 4]), (2, [1, 2, 3]), (1, [2]), (0, [1, 3, 4]),
        (1, [3, 4]), (2, [4]), (3, [3]), (3, [1])]) (by decide)⟩

theorem shortest_6_2 : Shortest (EnoughByAnswer (times 6 2 (by decide) (by decide)) ⟨0, by decide⟩) 18 :=
  ⟨fun w hw => by have := times_lower_even 6 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 1) (n := 18) (by decide)
      (N := 3455014023020100)
      (gs := [
        (0, [0, 1, 2, 3, 4, 5]), (1, [1]), (1, [5]), (1, [3]), (1, [4]), (1, [0]), (1, [2])]) (by decide)⟩

theorem shortest_6_3 : Shortest (EnoughByAnswer (times 6 3 (by decide) (by decide)) ⟨0, by decide⟩) 27 :=
  ⟨fun w hw => by have := times_lower_odd 6 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 5) (n := 27) (by decide)
      (N := 213010242214250004554034532)
      (gs := [
        (0, [0, 3, 5]), (1, [5]), (2, [4, 5]), (1, [0, 4]), (2, [0, 3]), (1, [2, 3]), (0, [1, 4]), (2, [1, 2]),
        (0, [2]), (1, [1])]) (by decide)⟩

theorem shortest_6_4 : Shortest (EnoughByAnswer (times 6 4 (by decide) (by decide)) ⟨0, by decide⟩) 36 :=
  ⟨fun w hw => by have := times_lower_even 6 4 2 (by decide) (by decide) rfl 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 36) (by decide)
      (N := 511452314143331015505340421012535215)
      (gs := [
        (0, [0, 5]), (1, [0, 1, 2, 4]), (2, [0, 1]), (3, [0, 2]), (3, [1, 5]), (2, [3, 4, 5]), (0, [2, 3]),
        (3, [3, 4]), (1, [5]), (0, [1]), (1, [3]), (0, [4]), (2, [2])]) (by decide)⟩

theorem shortest_6_5 : Shortest (EnoughByAnswer (times 6 5 (by decide) (by decide)) ⟨0, by decide⟩) 45 :=
  ⟨fun w hw => by have := times_lower_odd 6 5 2 (by decide) (by decide) rfl (by decide) 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 2) (n := 45) (by decide)
      (N := 5154110125205445331334411242203534330503230)
      (gs := [
        (0, [0, 2, 3]), (1, [2, 5]), (2, [2, 3]), (3, [2, 4]), (4, [0, 2]), (2, [0, 4, 5]), (3, [1, 3, 5]),
        (1, [0, 1]), (4, [1, 3]), (0, [1, 4]), (4, [4, 5]), (0, [5]), (3, [0]), (1, [4]), (2, [1]), (1, [3])]) (by decide)⟩

theorem shortest_7_2 : Shortest (EnoughByAnswer (times 7 2 (by decide) (by decide)) ⟨0, by decide⟩) 21 :=
  ⟨fun w hw => by have := times_lower_even 7 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 21) (by decide)
      (N := 3456601502403020100)
      (gs := [
        (0, [0, 1, 2, 3, 4, 5, 6]), (1, [0]), (1, [5]), (1, [4]), (1, [1]), (1, [6]), (1, [2]), (1, [3])]) (by decide)⟩

theorem shortest_7_3 : Shortest (EnoughByAnswer (times 7 3 (by decide) (by decide)) ⟨0, by decide⟩) 31 :=
  ⟨fun w hw => by have := times_lower_odd 7 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 31) (by decide)
      (N := 135534206623344621164263035200)
      (gs := [
        (0, [0, 2]), (1, [0, 1, 3]), (2, [0]), (2, [1, 2, 6]), (1, [2, 5]), (0, [4, 5, 6]), (2, [5]), (1, [6]),
        (2, [3, 4]), (0, [3]), (0, [1]), (1, [4])]) (by decide)⟩

theorem shortest_7_4 : Shortest (EnoughByAnswer (times 7 4 (by decide) (by decide)) ⟨0, by decide⟩) 42 :=
  ⟨fun w hw => by have := times_lower_even 7 4 2 (by decide) (by decide) rfl 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 42) (by decide)
      (N := 301612240134031615344610203425125636605553)
      (gs := [
        (0, [0]), (1, [0, 3, 6]), (2, [0, 1, 5]), (3, [0, 2, 5]), (0, [5, 6]), (3, [1, 4, 6]), (0, [1, 3, 4]),
        (1, [1]), (2, [2, 3]), (1, [2, 4]), (1, [5]), (0, [2]), (3, [3]), (2, [4]), (2, [6])]) (by decide)⟩

theorem shortest_7_5 : Shortest (EnoughByAnswer (times 7 5 (by decide) (by decide)) ⟨0, by decide⟩) 53 :=
  ⟨fun w hw => by have := times_lower_odd 7 5 2 (by decide) (by decide) rfl (by decide) 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 1) (n := 53) (by decide)
      (N := 30655401534164642656102623312011221263523545025042323)
      (gs := [
        (0, [1, 3]), (1, [1, 2]), (2, [0, 1, 4]), (3, [1, 5]), (4, [1, 4]), (1, [3, 4, 5, 6]), (0, [4, 5]),
        (3, [2, 4]), (4, [0, 2]), (3, [0, 3]), (0, [0, 6]), (4, [3, 6]), (2, [2, 3]), (2, [5, 6]), (0, [2]),
        (4, [5]), (1, [0]), (3, [6])]) (by decide)⟩

theorem shortest_7_6 : Shortest (EnoughByAnswer (times 7 6 (by decide) (by decide)) ⟨0, by decide⟩) 64 :=
  ⟨fun w hw => by have := times_lower_even 7 6 3 (by decide) (by decide) rfl 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 64) (by decide)
      (N := 1055241235116644615216541404562043065063426462320244322520013601)
      (gs := [
        (0, [0]), (1, [0, 4]), (2, [0, 1, 5]), (3, [0, 3, 4]), (4, [0, 4, 6]), (5, [0, 1, 2, 6]), (0, [1, 4]),
        (5, [4, 5]), (2, [4]), (1, [3, 5, 6]), (4, [1, 2, 3]), (0, [3, 5]), (2, [3, 6]), (3, [2, 5]),
        (0, [2, 6]), (1, [1, 2]), (3, [6]), (5, [3]), (2, [2]), (3, [1]), (4, [5])]) (by decide)⟩

theorem shortest_8_2 : Shortest (EnoughByAnswer (times 8 2 (by decide) (by decide)) ⟨0, by decide⟩) 24 :=
  ⟨fun w hw => by have := times_lower_even 8 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 24) (by decide)
      (N := 4567701602503403020100)
      (gs := [
        (0, [0, 1, 2, 3, 4, 5, 6, 7]), (1, [4]), (1, [1]), (1, [7]), (1, [5]), (1, [6]), (1, [2]), (1, [3]),
        (1, [0])]) (by decide)⟩

theorem shortest_8_3 : Shortest (EnoughByAnswer (times 8 3 (by decide) (by decide)) ⟨0, by decide⟩) 36 :=
  ⟨fun w hw => by have := times_lower_odd 8 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 36) (by decide)
      (N := 200046233434130655106473527701757752)
      (gs := [
        (0, [4]), (1, [2, 3, 4]), (2, [4, 7]), (0, [0, 2, 7]), (2, [1, 2, 5]), (1, [5, 7]), (0, [1, 3]),
        (0, [5]), (2, [3, 6]), (1, [1]), (1, [0, 6]), (0, [6]), (2, [0])]) (by decide)⟩

theorem shortest_8_4 : Shortest (EnoughByAnswer (times 8 4 (by decide) (by decide)) ⟨0, by decide⟩) 48 :=
  ⟨fun w hw => by have := times_lower_even 8 4 2 (by decide) (by decide) rfl 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 48) (by decide)
      (N := 302200630412321060437552157134744242671676506573)
      (gs := [
        (0, [0, 1, 5]), (1, [0, 1]), (2, [0, 2, 4]), (3, [0, 7]), (3, [1, 2]), (1, [2, 3, 5]), (2, [1, 6]),
        (3, [5, 6]), (0, [2]), (2, [5]), (0, [3, 6]), (1, [6, 7]), (0, [4, 7]), (3, [3, 4]), (2, [3]), (2, [7]),
        (1, [4])]) (by decide)⟩

theorem shortest_8_5 : Shortest (EnoughByAnswer (times 8 5 (by decide) (by decide)) ⟨0, by decide⟩) 60 :=
  ⟨fun w hw => by have := times_lower_odd 8 5 2 (by decide) (by decide) rfl (by decide) 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 2) (n := 60) (by decide)
      (N := 106616750214233763660161300552373040542267025445647533135741)
      (gs := [
        (0, [2, 3]), (1, [2]), (2, [2, 3, 6]), (3, [0, 2, 7]), (4, [1, 2]), (1, [1, 3, 7]), (4, [0, 3, 5]),
        (0, [5, 6, 7]), (3, [3, 4]), (3, [1, 6]), (2, [0, 7]), (4, [7]), (2, [1, 5]), (1, [4, 5]), (0, [0, 4]),
        (4, [4, 6]), (0, [1]), (3, [5]), (2, [4]), (1, [0]), (1, [6])]) (by decide)⟩

theorem shortest_8_6 : Shortest (EnoughByAnswer (times 8 6 (by decide) (by decide)) ⟨0, by decide⟩) 73 :=
  ⟨fun w hw => by have := times_lower_even 8 6 3 (by decide) (by decide) rfl 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 5) (n := 73) (by decide)
      (N := 2117137625703747724440453107302360046721605761156514304162325427150653432)
      (gs := [
        (0, [1, 5]), (1, [5, 7]), (2, [4, 5, 7]), (3, [1, 3, 5]), (4, [5]), (5, [3, 5]), (4, [1, 3, 7]),
        (5, [1, 2, 6, 7]), (1, [1, 2, 4]), (0, [0, 3, 4]), (2, [0, 1]), (3, [0, 7]), (4, [0, 2]), (1, [0, 6]),
        (2, [3, 6]), (3, [2, 4]), (4, [4, 6]), (5, [4]), (0, [2, 6]), (2, [2]), (1, [3]), (3, [6]), (5, [0]),
        (0, [7])]) (by decide)⟩

theorem shortest_8_7 : Shortest (EnoughByAnswer (times 8 7 (by decide) (by decide)) ⟨0, by decide⟩) 85 :=
  ⟨fun w hw => by have := times_lower_odd 8 7 3 (by decide) (by decide) rfl (by decide) 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 85) (by decide)
      (N := 1034177353327165652624107706212554772423600636755372121442246020565776034514205315031)
      (gs := [
        (0, [0, 2, 7]), (1, [0, 4]), (2, [0]), (3, [0, 7]), (4, [0, 3, 6]), (5, [0, 6]), (6, [0, 1, 4, 5]),
        (2, [4, 6, 7]), (1, [1, 6, 7]), (5, [3, 4, 7]), (4, [2, 5, 7]), (3, [2, 4]), (0, [3, 4]), (0, [1, 6]),
        (3, [5, 6]), (3, [1, 3]), (5, [1, 5]), (2, [1, 2]), (1, [2, 5]), (2, [3, 5]), (6, [2, 3]), (5, [2]),
        (4, [1]), (0, [5]), (6, [7]), (4, [4]), (1, [3]), (6, [6])]) (by decide)⟩

theorem shortest_9_2 : Shortest (EnoughByAnswer (times 9 2 (by decide) (by decide)) ⟨0, by decide⟩) 27 :=
  ⟨fun w hw => by have := times_lower_even 9 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 27) (by decide)
      (N := 4567880170260350403020100)
      (gs := [
        (0, [0, 1, 2, 3, 4, 5, 6, 7, 8]), (1, [4]), (1, [0]), (1, [8]), (1, [5]), (1, [3]), (1, [1]), (1, [6]),
        (1, [7]), (1, [2])]) (by decide)⟩

theorem shortest_9_3 : Shortest (EnoughByAnswer (times 9 3 (by decide) (by decide)) ⟨0, by decide⟩) 40 :=
  ⟨fun w hw => by have := times_lower_odd 9 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 40) (by decide)
      (N := 1164543306803614700245862284841274785081)
      (gs := [
        (0, [4, 8]), (1, [4]), (2, [2, 4, 7]), (1, [1, 7, 8]), (0, [1, 2]), (2, [3, 8]), (0, [0, 7]),
        (1, [2, 5, 6]), (2, [0, 6]), (0, [6]), (0, [3, 5]), (2, [5]), (1, [0]), (1, [3]), (2, [1])]) (by decide)⟩

theorem shortest_9_4 : Shortest (EnoughByAnswer (times 9 4 (by decide) (by decide)) ⟨0, by decide⟩) 54 :=
  ⟨fun w hw => by have := times_lower_even 9 4 2 (by decide) (by decide) rfl 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 54) (by decide)
      (N := 18478125273725168808101666430217618442335470406453570)
      (gs := [
        (0, [4]), (1, [4, 6, 8]), (2, [2, 4]), (3, [4, 5]), (0, [0, 2, 5, 6]), (2, [5, 8]), (1, [3, 5]),
        (3, [0, 7, 8]), (3, [2, 3]), (2, [0, 1, 6]), (0, [8]), (3, [6]), (0, [1, 3, 7]), (2, [3]), (1, [1, 7]),
        (1, [2]), (2, [7]), (1, [0]), (3, [1])]) (by decide)⟩

theorem shortest_9_5 : Shortest (EnoughByAnswer (times 9 5 (by decide) (by decide)) ⟨0, by decide⟩) 68 :=
  ⟨fun w hw => by have := times_lower_odd 9 5 2 (by decide) (by decide) rfl (by decide) 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 2) (n := 68) (by decide)
      (N := 31048464015070574821264877806624202722671753003870843561620543475633)
      (gs := [
        (0, [2, 5, 7, 8]), (1, [1, 2]), (2, [2, 5]), (3, [2, 4]), (4, [2, 6]), (3, [1, 5, 6]), (4, [1, 5]),
        (1, [3, 5]), (2, [0, 3, 6, 7]), (1, [4, 6, 8]), (0, [0, 1]), (4, [0, 4]), (3, [0, 8]), (4, [7, 8]),
        (1, [0]), (2, [8]), (3, [3, 7]), (0, [3, 4]), (2, [4]), (1, [7]), (0, [6]), (4, [3]), (2, [1])]) (by decide)⟩

theorem shortest_9_6 : Shortest (EnoughByAnswer (times 9 6 (by decide) (by decide)) ⟨0, by decide⟩) 82 :=
  ⟨fun w hw => by have := times_lower_even 9 6 3 (by decide) (by decide) rfl 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 5) (n := 82) (by decide)
      (N := 2010221120547356453623720626878086164037662143277476508414588533604355301517702482)
      (gs := [
        (0, [5, 8]), (1, [5]), (2, [2, 3, 5]), (3, [4, 5, 8]), (4, [5, 7]), (5, [5, 6]), (1, [1, 2, 6, 7, 8]),
        (4, [0, 3, 6, 8]), (5, [2, 8]), (0, [4, 6]), (5, [1, 3, 4]), (2, [4, 7]), (0, [1, 3, 7]), (3, [2, 7]),
        (1, [0, 4]), (3, [1, 6]), (2, [0, 1]), (3, [0, 3]), (0, [0, 2]), (4, [1]), (5, [0]), (4, [4]), (4, [2]),
        (2, [8]), (2, [6]), (1, [3]), (5, [7])]) (by decide)⟩

theorem shortest_9_7 : Shortest (EnoughByAnswer (times 9 7 (by decide) (by decide)) ⟨0, by decide⟩) 96 :=
  ⟨fun w hw => by have := times_lower_odd 9 7 3 (by decide) (by decide) rfl (by decide) 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 8) (n := 96) (by decide)
      (N := 107362203648764542786876125081663138311812863301514716228474670275888075357004217063554502634041)
      (gs := [
        (0, [1, 8]), (1, [2, 8]), (2, [3, 8]), (3, [1, 7, 8]), (4, [0, 2, 6, 8]), (5, [0, 2, 8]), (6, [4, 5, 8]),
        (2, [1, 2, 4]), (0, [2, 5, 7]), (3, [2, 4]), (5, [1, 5, 6]), (6, [0, 1]), (0, [0, 4]), (1, [4, 6]),
        (2, [5, 6, 7]), (1, [0, 7]), (6, [6, 7]), (3, [0, 3]), (0, [3, 6]), (4, [4, 5]), (1, [3, 5]),
        (4, [1, 3]), (5, [3, 7]), (6, [3]), (3, [6]), (5, [4]), (3, [5]), (2, [0]), (4, [7]), (6, [2]), (1, [1])]) (by decide)⟩

theorem shortest_9_8 : Shortest (EnoughByAnswer (times 9 8 (by decide) (by decide)) ⟨0, by decide⟩) 110 :=
  ⟨fun w hw => by have := times_lower_even 9 8 4 (by decide) (by decide) rfl 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 8) (n := 110) (by decide)
      (N := 41031436085533861782767133248122166415002784616820138025783736237566030413546705275884506507575143048675373224)
      (gs := [
        (0, [0, 1, 6, 8]), (1, [8]), (2, [5, 8]), (3, [2, 5, 8]), (4, [3, 8]), (5, [4, 8]), (6, [4, 7, 8]),
        (7, [0, 7, 8]), (1, [0, 3, 4, 5]), (6, [0, 2, 3]), (2, [1, 3, 7]), (0, [3, 7]), (3, [1, 3]), (5, [3, 6]),
        (4, [1, 4, 6]), (3, [4, 7]), (2, [0, 4]), (7, [4, 6]), (4, [5, 7]), (7, [1, 2, 5]), (5, [1, 5]),
        (6, [5, 6]), (3, [0, 6]), (5, [2, 7]), (1, [1, 2]), (2, [2, 6]), (4, [0, 2]), (0, [5]), (5, [0]),
        (7, [3]), (1, [7]), (6, [1]), (1, [6]), (0, [4]), (0, [2])]) (by decide)⟩

theorem shortest_10_2 : Shortest (EnoughByAnswer (times 10 2 (by decide) (by decide)) ⟨0, by decide⟩) 30 :=
  ⟨fun w hw => by have := times_lower_even 10 2 1 (by decide) (by decide) rfl 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 30) (by decide)
      (N := 5678990180270360450403020100)
      (gs := [
        (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (1, [4]), (1, [8]), (1, [5]), (1, [9]), (1, [6]), (1, [0]),
        (1, [7]), (1, [3]), (1, [1]), (1, [2])]) (by decide)⟩

theorem shortest_10_3 : Shortest (EnoughByAnswer (times 10 3 (by decide) (by decide)) ⟨0, by decide⟩) 45 :=
  ⟨fun w hw => by have := times_lower_odd 10 3 1 (by decide) (by decide) rfl (by decide) 0 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 45) (by decide)
      (N := 329233050126643568119634972101340679683878756)
      (gs := [
        (0, [4]), (1, [1, 4, 6, 2, 9]), (2, [3, 7, 4]), (0, [0, 2, 3, 8]), (2, [0, 5, 9]), (0, [7, 9]),
        (2, [6, 8]), (1, [7]), (0, [1, 5]), (1, [8]), (2, [1]), (0, [6]), (2, [2]), (1, [5]), (1, [0]), (1, [3])]) (by decide)⟩

theorem shortest_10_4 : Shortest (EnoughByAnswer (times 10 4 (by decide) (by decide)) ⟨0, by decide⟩) 60 :=
  ⟨fun w hw => by have := times_lower_even 10 4 2 (by decide) (by decide) rfl 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 4) (n := 60) (by decide)
      (N := 674565599908021177850244497066213268883376628933372155310341)
      (gs := [
        (0, [2, 3, 4]), (1, [2, 4]), (2, [1, 4, 6]), (3, [4]), (3, [2, 6, 8]), (1, [0, 1, 3, 8, 9]),
        (0, [0, 6, 7]), (2, [2]), (3, [1, 7]), (2, [0, 5, 7]), (1, [6]), (0, [5, 8]), (1, [7]), (0, [1]),
        (2, [8]), (3, [0]), (3, [5, 9]), (2, [3, 9]), (0, [9]), (1, [5]), (3, [3])]) (by decide)⟩

theorem shortest_10_5 : Shortest (EnoughByAnswer (times 10 5 (by decide) (by decide)) ⟨0, by decide⟩) 75 :=
  ⟨fun w hw => by have := times_lower_odd 10 5 2 (by decide) (by decide) rfl (by decide) 1 (by decide) w hw; omega,
    checkAnswer_sound (s := 3) (n := 75) (by decide)
      (N := 500125494356537792407334635878848166448211639027742822061899076905330099715)
      (gs := [
        (0, [0, 3, 5]), (1, [3, 4, 6]), (2, [3]), (3, [0, 2, 3]), (4, [3, 6, 9]), (2, [0, 6]), (3, [5, 6]),
        (2, [4, 5, 8]), (0, [2, 4, 9]), (4, [2, 4]), (1, [2, 8]), (4, [0, 8]), (3, [1, 4]), (2, [2]),
        (0, [1, 8]), (1, [0]), (3, [7, 8]), (2, [7, 9]), (1, [1, 9]), (4, [1, 7]), (1, [5, 7]), (2, [1]),
        (4, [5]), (0, [7]), (3, [9]), (0, [6])]) (by decide)⟩

theorem shortest_10_6 : Shortest (EnoughByAnswer (times 10 6 (by decide) (by decide)) ⟨0, by decide⟩) 91 :=
  ⟨fun w hw => by have := times_lower_even 10 6 3 (by decide) (by decide) rfl 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 0) (n := 91) (by decide)
      (N := 9075228414815101044418829920924673117574538748768629356360272533787065310547895591632974029)
      (gs := [
        (0, [0, 3, 5]), (1, [0, 2, 3, 6, 8]), (2, [0, 4]), (3, [0, 2, 4]), (4, [0, 1]), (5, [0, 9]),
        (5, [1, 3, 4, 7]), (2, [1, 2, 5]), (4, [3, 4]), (0, [4, 6]), (4, [5, 8, 9]), (3, [3, 9]), (2, [6, 9]),
        (0, [8, 9]), (3, [1, 8]), (5, [2, 5]), (2, [7, 8]), (4, [2, 6]), (3, [6, 7]), (1, [4]), (1, [5, 7]),
        (0, [1, 7]), (0, [2]), (5, [6]), (4, [7]), (5, [8]), (3, [5]), (1, [1]), (1, [9]), (2, [3])]) (by decide)⟩

theorem shortest_10_7 : Shortest (EnoughByAnswer (times 10 7 (by decide) (by decide)) ⟨0, by decide⟩) 106 :=
  ⟨fun w hw => by have := times_lower_odd 10 7 3 (by decide) (by decide) rfl (by decide) 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 2) (n := 106) (by decide)
      (N := 9127457563294726461514441607866883141888258605202179606848040237924087353036399851178106287002487654319349)
      (gs := [
        (0, [0, 2, 4]), (1, [1, 2]), (2, [0, 2]), (3, [2, 3]), (4, [2, 7]), (5, [2, 5]), (6, [2, 5, 7]),
        (4, [0, 3, 5]), (5, [0, 1, 3]), (3, [0, 1]), (1, [0, 9]), (6, [0, 4, 6, 8]), (2, [1, 4]), (1, [3, 4]),
        (3, [4, 5]), (4, [1, 8, 9]), (2, [5, 8]), (0, [5, 9]), (1, [5, 6]), (0, [3, 8]), (2, [3, 6]),
        (0, [1, 6]), (5, [4, 7]), (3, [6, 7]), (1, [7, 8]), (2, [7, 9]), (5, [6, 9]), (3, [8, 9]), (6, [9]),
        (6, [3]), (5, [8]), (4, [6]), (4, [4]), (6, [1]), (0, [7])]) (by decide)⟩

theorem shortest_10_8 : Shortest (EnoughByAnswer (times 10 8 (by decide) (by decide)) ⟨0, by decide⟩) 122 :=
  ⟨fun w hw => by have := times_lower_even 10 8 4 (by decide) (by decide) rfl 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 2) (n := 122) (by decide)
      (N := 60991661955845935470475278811352397168001838412882401508426713947743189869855878449835662522331097703050647336531202349066)
      (gs := [
        (0, [0, 2, 4]), (1, [0, 2]), (2, [2, 7]), (3, [1, 2]), (4, [2, 3]), (5, [2, 5]), (6, [2]),
        (7, [2, 5, 7]), (6, [0, 1, 3, 5, 7]), (2, [0, 3, 5]), (5, [0, 1, 3]), (4, [0, 1]), (3, [0, 9]),
        (7, [0, 4, 6, 8]), (1, [1, 4]), (3, [3, 4]), (4, [4, 5]), (2, [1, 8, 9]), (1, [5, 8]), (0, [5, 9]),
        (3, [5, 6]), (0, [3, 8]), (1, [3, 6]), (0, [1, 6]), (5, [4, 7]), (4, [6, 7]), (3, [7, 8]), (1, [7, 9]),
        (6, [4, 9]), (0, [7]), (5, [6, 9]), (4, [8, 9]), (7, [1]), (2, [4]), (6, [6, 8]), (5, [8]), (7, [3]),
        (7, [9]), (2, [6])]) (by decide)⟩

theorem shortest_10_9 : Shortest (EnoughByAnswer (times 10 9 (by decide) (by decide)) ⟨0, by decide⟩) 138 :=
  ⟨fun w hw => by have := times_lower_odd 10 9 4 (by decide) (by decide) rfl (by decide) 2 (by decide) w hw; omega,
    checkAnswer_sound (s := 2) (n := 138) (by decide)
      (N := 507817662849050599434958664500842973145236798960404832824129917457357095931163818726823012108039555117667134075421403088696198264356470825)
      (gs := [
        (0, [2]), (1, [2, 7]), (2, [0, 2]), (3, [2, 5]), (4, [0, 2, 4]), (5, [1, 2]), (6, [2, 3]),
        (7, [0, 2, 4, 6, 9]), (8, [2, 5, 7]), (0, [0, 1, 3, 5, 7]), (1, [0, 3, 5]), (3, [0, 1, 3]), (6, [0, 1]),
        (8, [0, 4, 6, 8]), (5, [0, 9]), (2, [1, 4]), (5, [3, 4]), (6, [4, 5]), (1, [1, 8, 9]), (4, [1, 6]),
        (7, [1, 8]), (4, [3, 8]), (2, [5, 8]), (2, [3, 6]), (5, [5, 6]), (3, [4, 7]), (6, [6, 7]), (5, [7, 8]),
        (4, [5, 9]), (2, [7, 9]), (7, [3, 7]), (0, [4, 9]), (3, [6, 9]), (4, [7]), (0, [6, 8]), (6, [8, 9]),
        (8, [9]), (8, [3]), (3, [8]), (1, [6]), (8, [1]), (7, [5]), (1, [4])]) (by decide)⟩

/-- **b進の ×j(3進から10進まで、j は 2 から b−1 まで)。答えだけなら、最短は answerDigits の表のとおり。**
    10進なら ×2 から順に 30、45、60、75、91、106、122、138 桁。 -/
theorem answer_only (b j : Nat) (hb : b ≤ 10) (h2 : 2 ≤ j) (hj : j < b) :
    Shortest (EnoughByAnswer (times b j (by omega) (by omega)) ⟨0, by omega⟩) (answerDigits b j) := by
  have h : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl : j = 2 := by omega
    exact shortest_3_2
  · have h : j = 2 ∨ j = 3 := by omega
    rcases h with rfl | rfl
    · exact shortest_4_2
    · exact shortest_4_3
  · have h : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases h with rfl | rfl | rfl
    · exact shortest_5_2
    · exact shortest_5_3
    · exact shortest_5_4
  · have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact shortest_6_2
    · exact shortest_6_3
    · exact shortest_6_4
    · exact shortest_6_5
  · have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact shortest_7_2
    · exact shortest_7_3
    · exact shortest_7_4
    · exact shortest_7_5
    · exact shortest_7_6
  · have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact shortest_8_2
    · exact shortest_8_3
    · exact shortest_8_4
    · exact shortest_8_5
    · exact shortest_8_6
    · exact shortest_8_7
  · have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shortest_9_2
    · exact shortest_9_3
    · exact shortest_9_4
    · exact shortest_9_5
    · exact shortest_9_6
    · exact shortest_9_7
    · exact shortest_9_8
  · have h : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact shortest_10_2
    · exact shortest_10_3
    · exact shortest_10_4
    · exact shortest_10_5
    · exact shortest_10_6
    · exact shortest_10_7
    · exact shortest_10_8
    · exact shortest_10_9

#print axioms times_correct
#print axioms even_namings
#print axioms times_lower_even
#print axioms times_lower_odd
#print axioms with_working
#print axioms answer_only

end Multiplication
