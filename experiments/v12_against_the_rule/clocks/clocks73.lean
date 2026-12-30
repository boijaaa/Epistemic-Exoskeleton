/-
  規則 73　時計の列

  黒 1 マスから始めた規則 73 の模様は、次の「時計の列」と同じものである。

    ・時計が横にずっと並んでいる。まん中の時計だけ段 1 に鳴り、ほかは全部、段 0 に鳴る。
    ・鳴った瞬間に、両どなりのうちちょうど 1 つが同時に鳴っていたら、次は 3 段後に鳴る。
      そうでなければ(両方鳴った、または両方鳴らなかったら)、次は 2 段後に鳴る。

  ■ 証明していること(すべての段 t、すべての時計 i について)
  1. even_cells   偶数番目のマス 2i は、時計 i が鳴っている段だけ白い
  2. odd_cells    奇数番目のマス 2i+1 は、1 つ前の段で両どなりの時計 i と i+1 が同時に鳴ったときだけ黒い
                  (段 0 では白。odd_start)
  3. next_ring    時計は、鳴ってから 2 段後か 3 段後に必ずまた鳴り、そのあいだは鳴らない。
                  3 段後になるのは、ちょうど 1 つのとなりが同時に鳴ったとき
  4. edge_four    右端から 4 番目のマスは、段を 4 で割った余りが 0 か 1 のときだけ黒い
                  だから、行の右端の並びがもとに戻る周期は、4 の倍数に限る(period_four)

  ■ 証明していないこと
     時計の鳴り方が、いつか決まったくり返しに落ち着くかどうか。

  ■ 確かめ方
       lean clocks73.lean
     Lean 4.13.0。外部パッケージなし。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。
-/

namespace Clocks

/-- Wolfram の番号付け。左・中・右の 3 マスを 2 進数と見て、規則番号のその桁を次の状態にする。 -/
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが ON(黒)。 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-- 段 t で、時計 i が次に鳴るまでの残りの段数。0 なら、いま鳴っている。 -/
def wait : Nat → Int → Nat
  | 0, i => if i = 0 then 1 else 0
  | t + 1, i =>
    match wait t i with
    | 0 => if decide (wait t (i - 1) = 0) = decide (wait t (i + 1) = 0) then 1 else 2
    | n + 1 => n

/-- 段 t に時計 i が鳴っているか。 -/
def rings (t : Nat) (i : Int) : Bool := decide (wait t i = 0)

/-- 奇数番目のマス 2i+1 の色を、時計で書いたもの。 -/
def both : Nat → Int → Bool
  | 0, _ => false
  | t + 1, i => rings t i && rings t (i + 1)

theorem wait_zero (t : Nat) (i : Int) (h : wait t i = 0) :
    wait (t + 1) i = if rings t (i - 1) = rings t (i + 1) then 1 else 2 := by
  simp only [wait, h, rings]

theorem wait_succ (t : Nat) (i : Int) (n : Nat) (h : wait t i = n + 1) : wait (t + 1) i = n := by
  simp only [wait, h]

theorem wait_le (t : Nat) (i : Int) : wait t i ≤ 2 := by
  induction t with
  | zero => simp only [wait]; split <;> omega
  | succ t ih =>
    cases h : wait t i with
    | zero => rw [wait_zero t i h]; split <;> omega
    | succ n => rw [wait_succ t i n h]; omega

theorem rule_ends : ∀ a b o : Bool, (o = true → a = false ∧ b = false) → rule 73 (!a) o (!b) = (a && b) := by decide

theorem rule_xor : ∀ a b : Bool, rule 73 a true b = !decide (a = b) := by decide

/-- 奇数番目のマスが黒なら、その両どなりの時計は、いまは鳴っていない。 -/
theorem both_quiet (t : Nat) (i : Int) (h : both t i = true) : rings t i = false ∧ rings t (i + 1) = false := by
  cases t with
  | zero => cases h
  | succ t =>
    simp only [both, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [rings, decide_eq_true_eq] at h1 h2
    constructor
    · simp only [rings, decide_eq_false_iff_not]; rw [wait_zero t i h1]; split <;> omega
    · simp only [rings, decide_eq_false_iff_not]; rw [wait_zero t (i + 1) h2]; split <;> omega

/-- 時計が鳴っているとき、その両どなりの奇数番目のマスは白い。 -/
theorem ringing_white (t : Nat) (i : Int) (h : rings t i = true) : both t (i - 1) = false ∧ both t i = false := by
  constructor
  · cases h2 : both t (i - 1) with
    | false => rfl
    | true => have := (both_quiet t (i - 1) h2).2; rw [show i - 1 + 1 = i by omega, h] at this; cases this
  · cases h2 : both t i with
    | false => rfl
    | true => have := (both_quiet t i h2).1; rw [h] at this; cases this

/-- 鳴っていない時計は、両どなりのマスの色が同じなら次に鳴り、違うなら次も鳴らない。 -/
theorem quiet_step (t : Nat) (i : Int) (h : rings t i = false) :
    rings (t + 1) i = decide (both t (i - 1) = both t i) := by
  have hw : wait t i ≠ 0 := by simpa only [rings, decide_eq_false_iff_not] using h
  cases t with
  | zero =>
    have hi : i = 0 := by
      by_cases e : i = 0
      · exact e
      · exact absurd (by simp only [wait, if_neg e]) hw
    subst hi; decide
  | succ s =>
    have e1 : both (s + 1) (i - 1) = (rings s (i - 1) && rings s i) := by
      show (rings s (i - 1) && rings s (i - 1 + 1)) = _
      rw [show i - 1 + 1 = i by omega]
    have e2 : both (s + 1) i = (rings s i && rings s (i + 1)) := rfl
    rw [e1, e2]
    cases hs : wait s i with
    | zero =>
      have r : rings s i = true := by simp only [rings, hs, decide_True]
      simp only [r, Bool.and_true, Bool.true_and]
      have hz := wait_zero s i hs
      by_cases e : rings s (i - 1) = rings s (i + 1)
      · rw [if_pos e] at hz
        rw [decide_eq_true e]; simp only [rings, wait_succ (s + 1) i 0 hz, decide_True]
      · rw [if_neg e] at hz
        rw [decide_eq_false e]; simp only [rings, wait_succ (s + 1) i 1 hz]; decide
    | succ n =>
      have r : rings s i = false := by simp only [rings, hs]; exact decide_eq_false (by omega)
      simp only [r, Bool.and_false, Bool.false_and]
      have hn := wait_succ s i n hs
      have hle := wait_le s i
      have : n = 1 := by omega
      subst this
      simp only [rings, wait_succ (s + 1) i 0 hn]

theorem main (t : Nat) : (∀ i : Int, cell 73 t (2 * i) = !rings t i) ∧ (∀ i : Int, cell 73 t (2 * i + 1) = both t i) := by
  induction t with
  | zero =>
    constructor
    · intro i
      by_cases h : i = 0
      · subst h; decide
      · have a : cell 73 0 (2 * i) = false := by simp only [cell]; exact decide_eq_false (by omega)
        have b : rings 0 i = true := by simp only [rings, wait, if_neg h, decide_True]
        rw [a, b]; rfl
    · intro i
      simp only [cell, both]; exact decide_eq_false (by omega)
  | succ t ih =>
    obtain ⟨he, ho⟩ := ih
    constructor
    · intro i
      show rule 73 (cell 73 t (2 * i - 1)) (cell 73 t (2 * i)) (cell 73 t (2 * i + 1)) = _
      rw [show 2 * i - 1 = 2 * (i - 1) + 1 by omega, ho (i - 1), he i, ho i]
      cases r : rings t i with
      | true =>
        obtain ⟨a, b⟩ := ringing_white t i r
        rw [a, b]
        have hw : wait t i = 0 := by simpa only [rings, decide_eq_true_eq] using r
        have : rings (t + 1) i = false := by
          simp only [rings, decide_eq_false_iff_not]; rw [wait_zero t i hw]; split <;> omega
        rw [this]; decide
      | false => rw [quiet_step t i r, Bool.not_false, rule_xor]
    · intro i
      show rule 73 (cell 73 t (2 * i + 1 - 1)) (cell 73 t (2 * i + 1)) (cell 73 t (2 * i + 1 + 1)) = _
      rw [show 2 * i + 1 - 1 = 2 * i by omega, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, he i, ho i, he (i + 1)]
      exact rule_ends _ _ _ (both_quiet t i)

/-- 1. 偶数番目のマス 2i は、時計 i が鳴っている段だけ白い。 -/
theorem even_cells (t : Nat) (i : Int) : cell 73 t (2 * i) = !rings t i := (main t).1 i

/-- 2. 奇数番目のマス 2i+1 は、1 つ前の段で時計 i と i+1 が同時に鳴ったときだけ黒い。 -/
theorem odd_cells (t : Nat) (i : Int) : cell 73 (t + 1) (2 * i + 1) = (rings t i && rings t (i + 1)) := (main (t + 1)).2 i

theorem odd_start (i : Int) : cell 73 0 (2 * i + 1) = false := (main 0).2 i

/-- 3. 鳴ってから、次に鳴るまで。 -/
theorem next_ring (t : Nat) (i : Int) (h : rings t i = true) :
    rings (t + 1) i = false ∧
    (rings (t + 2) i = true ↔ rings t (i - 1) = rings t (i + 1)) ∧
    (rings t (i - 1) ≠ rings t (i + 1) → rings (t + 3) i = true) := by
  have hw : wait t i = 0 := by simpa only [rings, decide_eq_true_eq] using h
  have hz := wait_zero t i hw
  by_cases e : rings t (i - 1) = rings t (i + 1)
  · rw [if_pos e] at hz
    have h2 := wait_succ (t + 1) i 0 hz
    refine ⟨by simp only [rings, hz]; decide, ⟨fun _ => e, fun _ => by simp only [rings, h2]; decide⟩, fun n => absurd e n⟩
  · rw [if_neg e] at hz
    have h2 := wait_succ (t + 1) i 1 hz
    have h3 := wait_succ (t + 2) i 0 h2
    refine ⟨by simp only [rings, hz]; decide, ⟨fun k => absurd k (by simp only [rings, h2]; decide), fun k => absurd k e⟩, fun _ => by simp only [rings, h3]; decide⟩

/-! ## 右端の 4 段ごとのくり返し -/

/-- 光の届いていない外側は、偶数段で白、奇数段で黒。 -/
theorem far (t : Nat) (x : Int) (h : (t : Int) < x) : cell 73 t x = decide (t % 2 = 1) := by
  induction t generalizing x with
  | zero => simp only [cell]; rw [decide_eq_false (show ¬ (x = 0) by omega)]; decide
  | succ t ih =>
    show rule 73 _ _ _ = _
    rw [ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [e, show (t + 1) % 2 = 1 by omega]; decide
    · rw [e, show (t + 1) % 2 = 0 by omega]; decide

theorem edge0 (t : Nat) : cell 73 t t = decide (t % 2 = 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 73 (cell 73 t ((t + 1 : Nat) - 1)) (cell 73 t (t + 1 : Nat)) (cell 73 t ((t + 1 : Nat) + 1)) = _
    rw [show ((t + 1 : Nat) : Int) - 1 = t by omega, ih, far t _ (by omega), far t _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [e, show (t + 1) % 2 = 1 by omega]; decide
    · rw [e, show (t + 1) % 2 = 0 by omega]; decide

theorem edge1 (t : Nat) : cell 73 t ((t : Int) - 1) = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule 73 (cell 73 t (((t + 1 : Nat) : Int) - 1 - 1)) (cell 73 t (((t + 1 : Nat) : Int) - 1)) (cell 73 t (((t + 1 : Nat) : Int) - 1 + 1)) = _
    rw [show ((t + 1 : Nat) : Int) - 1 - 1 = (t : Int) - 1 by omega, show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega, ih, edge0,
      far t _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with e | e
    · rw [e]; decide
    · rw [e]; decide

theorem edge2 (t : Nat) : cell 73 (t + 1) (((t + 1 : Nat) : Int) - 2) = decide ((t + 1) % 2 = 0) := by
  induction t with
  | zero => decide
  | succ t ih =>
    show rule 73 (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 2 - 1)) (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 2))
      (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 2 + 1)) = _
    rw [show ((t + 1 + 1 : Nat) : Int) - 2 - 1 = ((t + 1 : Nat) : Int) - 2 by omega,
      show ((t + 1 + 1 : Nat) : Int) - 2 = ((t + 1 : Nat) : Int) - 1 by omega, ih, edge1,
      show ((t + 1 : Nat) : Int) - 1 + 1 = ((t + 1 : Nat) : Int) by omega, edge0]
    rcases Nat.mod_two_eq_zero_or_one (t + 1) with e | e
    · rw [e, show (t + 1 + 1) % 2 = 1 by omega]; decide
    · rw [e, show (t + 1 + 1) % 2 = 0 by omega]; decide

/-- 4. 右端から 4 番目のマスは、段を 4 で割った余りが 0 か 1 のときだけ黒い(段 1 から先)。 -/
theorem edge_four (t : Nat) : cell 73 (t + 1) (((t + 1 : Nat) : Int) - 3) = decide ((t + 1) % 4 < 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    show rule 73 (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 3 - 1)) (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 3))
      (cell 73 (t + 1) (((t + 1 + 1 : Nat) : Int) - 3 + 1)) = _
    rw [show ((t + 1 + 1 : Nat) : Int) - 3 - 1 = ((t + 1 : Nat) : Int) - 3 by omega,
      show ((t + 1 + 1 : Nat) : Int) - 3 = ((t + 1 : Nat) : Int) - 2 by omega, ih, edge2,
      show ((t + 1 : Nat) : Int) - 2 + 1 = ((t + 1 : Nat) : Int) - 1 by omega, edge1]
    have h : (t + 1) % 4 = 0 ∨ (t + 1) % 4 = 1 ∨ (t + 1) % 4 = 2 ∨ (t + 1) % 4 = 3 := by omega
    rcases h with e | e | e | e
    · rw [e, show (t + 1) % 2 = 0 by omega, show (t + 1 + 1) % 4 = 1 by omega]; decide
    · rw [e, show (t + 1) % 2 = 1 by omega, show (t + 1 + 1) % 4 = 2 by omega]; decide
    · rw [e, show (t + 1) % 2 = 0 by omega, show (t + 1 + 1) % 4 = 3 by omega]; decide
    · rw [e, show (t + 1) % 2 = 1 by omega, show (t + 1 + 1) % 4 = 0 by omega]; decide

/-- p 段ごとに見て、右端から 4 番目のマスの色がずっと変わらないなら、p は 4 の倍数。 -/
theorem period_four (T p : Nat)
    (h : ∀ s : Nat, cell 73 (T + p * s + 1) (((T + p * s + 1 : Nat) : Int) - 3) = cell 73 (T + 1) (((T + 1 : Nat) : Int) - 3)) :
    p % 4 = 0 := by
  have key : ∀ s : Nat, ((T + p * s + 1) % 4 < 2 ↔ (T + 1) % 4 < 2) := by
    intro s
    have := h s
    rw [edge_four, edge_four] at this
    exact decide_eq_decide.mp this
  have h2 := key 2
  have h3 := key 3
  omega

end Clocks

#print axioms Clocks.even_cells
#print axioms Clocks.odd_cells
#print axioms Clocks.next_ring
#print axioms Clocks.edge_four
#print axioms Clocks.period_four
