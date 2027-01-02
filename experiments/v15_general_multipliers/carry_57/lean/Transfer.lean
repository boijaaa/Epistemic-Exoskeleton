import ShortestBFS

/-!
Exact shortest length from one weighted transition power.

Vectors are natural-valued functions on graph states.
On the finite set supplied by ShortestBFS.graph_size, each nonaccepting row
adds one entry per digit, including multiplicities. An accepting row is a
single loop with weight B. No minimization or search for the first hit
enters the definition of the answer. The numbers and the graph can be huge.
-/
namespace Transfer
open Multiplication ProductGraph ShortestBFS

/-- Powers of a single transfer operator, acting on a column vector. -/
def power {V : Type} (T : (V → Nat) → V → Nat) : Nat → (V → Nat) → V → Nat
  | 0, v => v
  | n+1, v => T (power T n v)

theorem power_add {V : Type} (T : (V → Nat) → V → Nat) (n t : Nat) (v : V → Nat) :
    power T (n+t) v = power T n (power T t v) := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,power,ih]; rfl

section Graph
variable {b m : Nat} (A : Model m b) (B : Nat)

/-- One row of the weighted transition operator applied to v. -/
def transition (v : ShortestBFS.State m b → Nat) (x : ShortestBFS.State m b) : Nat :=
  if accepted x then B * v x
  else Multiplication.total ((digits b).map fun p => v (advance A x p))

private theorem sum_add_map {α : Type} (L : List α) (f g : α → Nat) :
    Multiplication.total (L.map fun x => f x + g x) =
      Multiplication.total (L.map f) + Multiplication.total (L.map g) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons,Multiplication.total,ih]
    omega

private theorem sum_scale_map {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    Multiplication.total (L.map fun x => c * f x) =
      c * Multiplication.total (L.map f) := by
  induction L with
  | nil => simp [Multiplication.total]
  | cons x L ih =>
    simp only [List.map_cons,Multiplication.total,ih,Nat.mul_add]

/-- The transition acts linearly over the natural numbers. -/
theorem transition_add (v w : ShortestBFS.State m b → Nat) :
    transition A B (fun x => v x + w x) =
      fun x => transition A B v x + transition A B w x := by
  funext x
  simp only [transition]
  split
  · exact Nat.mul_add _ _ _
  · exact sum_add_map (digits b) (fun p => v (advance A x p)) (fun p => w (advance A x p))

theorem transition_scale (c : Nat) (v : ShortestBFS.State m b → Nat) :
    transition A B (fun x => c * v x) = fun x => c * transition A B v x := by
  funext x
  simp only [transition]
  split
  · exact Nat.mul_left_comm _ _ _
  · exact sum_scale_map (digits b) c (fun p => v (advance A x p))

/-- The power can be evaluated entirely within any finite set closed under
    the digit transitions, in particular the set in ShortestBFS.graph_size. -/
theorem on_closed_graph (V : List (ShortestBFS.State m b))
    (closed : ∀ x ∈ V, ∀ p, advance A x p ∈ V) (n : Nat)
    (v w : ShortestBFS.State m b → Nat) (h : ∀ x ∈ V, v x = w x)
    (x : ShortestBFS.State m b) (hx : x ∈ V) :
    power (transition A B) n v x = power (transition A B) n w x := by
  induction n generalizing x with
  | zero => exact h _ hx
  | succ n ih =>
    simp only [power,transition]
    split
    · rw [ih x hx]
    · apply congrArg Multiplication.total
      apply List.map_congr_left
      intro p _
      exact ih _ (closed x hx p)

def indicator (x : ShortestBFS.State m b) : Nat := if accepted x then 1 else 0

/-- Evaluate the n-th power against the accepting indicator. -/
def score (n : Nat) (x : ShortestBFS.State m b) : Nat :=
  power (transition A B) n indicator x

theorem score_zero (x : ShortestBFS.State m b) :
    score A B 0 x = if accepted x then 1 else 0 := rfl

theorem score_goal (n : Nat) (x : ShortestBFS.State m b) (h : accepted x = true) :
    score A B n x = B^n := by
  induction n with
  | zero => rw [score_zero,if_pos h,Nat.pow_zero]
  | succ n ih =>
    change transition A B (score A B n) x = _
    rw [transition,if_pos h,ih,Nat.pow_succ,Nat.mul_comm]

theorem score_succ (n : Nat) (x : ShortestBFS.State m b) :
    score A B (n+1) x =
      if accepted x then B^(n+1)
      else Multiplication.total ((digits b).map fun p => score A B n (advance A x p)) := by
  by_cases ha : accepted x = true
  · rw [if_pos ha,score_goal A B _ _ ha]
  · change transition A B (score A B n) x = _
    rw [transition,if_neg ha,if_neg ha]

private theorem entry_le {a : Nat} {L : List Nat} (ha : a ∈ L) :
    a ≤ Multiplication.total L := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rw [Multiplication.total]
    rcases List.mem_cons.mp ha with rfl|h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- One accepting walk suffices for the lower bound. If it reached a goal
    earlier than its end, the remaining self-loops only help. -/
theorem from_witness (hB : 0 < B) (n : Nat) (x : ShortestBFS.State m b)
    (w : List (Fin b)) (hlen : w.length ≤ n)
    (hw : accepted (walk (advance A) x w) = true) :
    B^(n-w.length) ≤ score A B n x := by
  induction n generalizing x w with
  | zero =>
    have e : w = [] := List.length_eq_zero.mp (by omega)
    subst w
    change accepted x = true at hw
    rw [score_goal A B _ _ hw]
    exact Nat.le_refl _
  | succ n ih =>
    by_cases ha : accepted x = true
    · rw [score_goal A B _ _ ha]
      exact Nat.pow_le_pow_right hB (Nat.sub_le _ _)
    · cases w with
      | nil => exact (ha hw).elim
      | cons p w =>
        rw [List.length_cons] at hlen ⊢
        rw [score_succ,if_neg ha,Nat.succ_sub_succ_eq_sub]
        have hhit := ih (advance A x p) w (by omega) hw
        have mem := List.mem_map_of_mem
          (fun q => score A B n (advance A x q)) (mem_digits b p)
        exact Nat.le_trans hhit (entry_le mem)

/-- If every accepting continuation needs at least L digits, each
    branch can have at most n−L loops, and the fanout costs at most b^n. -/
theorem from_lower_bound (hb : 0 < b) (hB : 0 < B) (n : Nat)
    (x : ShortestBFS.State m b) (L : Nat)
    (hlow : ∀ w, accepted (walk (advance A) x w) = true → L ≤ w.length) :
    score A B n x ≤ b^n * B^(n-L) := by
  induction n generalizing x L with
  | zero =>
    rw [score_zero,Nat.zero_sub,Nat.pow_zero,Nat.pow_zero]
    split <;> decide
  | succ n ih =>
    by_cases ha : accepted x = true
    · have hz : L = 0 := Nat.eq_zero_of_le_zero (hlow [] ha)
      rw [score_goal A B _ _ ha,hz,Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
    · rw [score_succ,if_neg ha]
      have hl := total_le ((digits b).map fun p => score A B n (advance A x p))
        (b^n * B^(n+1-L)) (by
          intro t ht
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
          have hw : ∀ w, accepted (walk (advance A) (advance A x p) w) = true →
              L-1 ≤ w.length := by
            intro w h
            have h1 := hlow (p::w) h
            rw [List.length_cons] at h1
            omega
          have v := ih (advance A x p) (L-1) hw
          exact Nat.le_trans v (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hB (show n-(L-1) ≤ n+1-L by omega))))
      rw [List.length_map,digits_length,← Nat.mul_assoc,Nat.mul_comm b (b^n),
        ← Nat.pow_succ] at hl
      exact hl

/-- Two-sided estimate on the actual candidate graph. -/
theorem sandwich (o : Fin m) (zero : Fin b) (hB : 0 < B) {L U : Nat}
    (opt : Shortest (EnoughByAnswer A o) L) (room : L ≤ U) :
    B^(U-L) ≤ score A B U (initial A o zero) ∧
    score A B U (initial A o zero) ≤ b^U * B^(U-L) := by
  constructor
  · obtain ⟨w,hlen,hw⟩ := opt.2
    rw [← hlen] at room ⊢
    exact from_witness A B hB U _ w room ((accepted_iff A o zero w).mpr hw)
  · exact from_lower_bound A B (by have := zero.isLt; omega) hB U _ L
      (fun w hw => opt.1 w ((accepted_iff A o zero w).mp hw))

end Graph

/-- Number of binary bits per base-B digit. -/
def width (b U : Nat) := b*U+1

def radix (b U : Nat) := 2^(width b U)

theorem branches_lt_radix (b U : Nat) : b^U < radix b U := by
  have h := Nat.pow_le_pow_left (Nat.le_of_lt (Arbitrary.wide_enough (b:=2) (by decide) b)) U
  unfold radix width
  rw [Nat.pow_succ, Nat.pow_mul]
  have hp : 0 < (2^b)^U := Nat.pow_pos (Nat.pow_pos (by decide))
  omega

/-- Extract the leading base-B position by a binary logarithm. -/
theorem read_top {b U scoreValue e : Nat}
    (lo : (radix b U)^e ≤ scoreValue) (hi : scoreValue ≤ b^U * (radix b U)^e) :
    Nat.log2 scoreValue / (width b U) = e := by
  have hp : 0 < radix b U := Nat.pow_pos (by decide)
  have hs : scoreValue ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos hp) lo)
  have hhi : scoreValue < (radix b U)^(e+1) := by
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_right
      (branches_lt_radix b U) (Nat.pow_pos hp))
  apply Nat.div_eq_of_lt_le
  · apply (Nat.le_log2 hs).mpr
    rw [Nat.mul_comm,Nat.pow_mul]
    exact lo
  · apply (Nat.log2_lt hs).mpr
    rw [Nat.mul_comm,Nat.pow_mul]
    exact hhi

section Evaluation
variable {b m : Nat}

/-- A fixed power and one log readout. -/
def readLength (A : Model m b) (o : Fin m) (zero : Fin b) (U : Nat) : Nat :=
  U - Nat.log2 (score A (radix b U) U (initial A o zero)) / (b*U+1)

theorem readLength_eq (A : Model m b) (o : Fin m) (zero : Fin b) {L U : Nat}
    (opt : Shortest (EnoughByAnswer A o) L) (room : L ≤ U) :
    readLength A o zero U = L := by
  have h := sandwich A (radix b U) o zero (Nat.pow_pos (by decide)) opt room
  unfold readLength
  have top := read_top h.1 h.2
  unfold width at top
  rw [top,Nat.sub_sub_self room]

def horizon (b m k : Nat) : Nat := m*b*(3*k+1)+2*k

def lengthAt (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) : Nat :=
  readLength (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩ ⟨0,by omega⟩
    (horizon b m k)

/-- Universal exact evaluation for every k with m ≤ b^k. -/
theorem lengthAt_correct (hb : 2 ≤ b) (hm : 2 ≤ m) {k : Nat} (hk : m ≤ b^k) :
    Shortest (EnoughByAnswer (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩)
      (lengthAt hb hm k) := by
  obtain ⟨L,opt,_,upper⟩ := Arbitrary.arbitrary_bounds hb hm
  unfold lengthAt horizon
  rw [readLength_eq _ _ _ opt (upper k hk)]
  exact opt

/-- The score does not depend on a breadth-first search. Independently,
    both methods agree whenever the same sufficient horizon is given. -/
theorem agree (hb : 2 ≤ b) (hm : 2 ≤ m) {k : Nat} (hk : m ≤ b^k) :
    lengthAt hb hm k = ShortestBFS.boundedLength hb hm k := by
  obtain ⟨L,opt,_,upper⟩ := Arbitrary.arbitrary_bounds hb hm
  unfold lengthAt horizon ShortestBFS.boundedLength
  rw [readLength_eq _ _ _ opt (upper k hk),distance_eq _ _ _ opt (upper k hk)]

/-- k=m always works, so the formula needs only b and m. -/
def exactLength (b m : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) : Nat :=
  lengthAt hb hm m

theorem exact_correct (b m : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) :
    Shortest (EnoughByAnswer (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩)
      (exactLength b m hb hm) :=
  lengthAt_correct hb hm (Nat.le_of_lt (Arbitrary.wide_enough hb m))

end Evaluation

#print axioms power_add
#print axioms transition_add
#print axioms transition_scale
#print axioms on_closed_graph
#print axioms score_succ
#print axioms sandwich
#print axioms read_top
#print axioms readLength_eq
#print axioms lengthAt_correct
#print axioms agree
#print axioms exact_correct
end Transfer
