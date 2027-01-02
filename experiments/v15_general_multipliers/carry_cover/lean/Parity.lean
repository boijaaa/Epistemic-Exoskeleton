import any_base

/-! §1. Exact integer rounding of the parity lower bounds. -/
namespace Parity
open Multiplication

def lower (b m i : Nat) :=
  let C := 2*(m/2)-1 + 2^i + (b-1-i)*(m/2)
  1+2*m*b - (if m%2=0 then C else m*C/(m-1))

/-- Remove the scaled inequality in the odd case. The floor occurs in
    the subtracted upper bound on the number of groups. -/
private theorem odd_round {m t n x : Nat} (hm : 2 ≤ m) (ht : 0 < t)
    (h : (m-1) * (n - (x+m)) ≤ m * (t-1)) :
    n - m * (m-1-1+t) / (m-1) ≤ x := by
  have pos : 0 < m-1 := by omega
  have a : n - (x+m) ≤ m * (t-1) / (m-1) := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]; exact h
  rw [show m-1-1+t = (t-1)+(m-1) by omega,Nat.mul_add,Nat.mul_comm m (m-1),
    Nat.add_mul_div_left _ _ pos]
  omega

theorem lower_bound {b m i : Nat} (hm : 2 ≤ m) (hb : m ≤ b) (hi : i < b)
    (w : List (Fin b)) (hw : EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w) :
    lower b m i ≤ w.length := by
  unfold lower
  rw [Nat.mul_assoc 2]
  by_cases he : m%2=0
  · have h := times_lower_even b m (m/2) (by omega) hb (by omega) i hi w hw
    simp only [if_pos he]
    omega
  · have h := times_lower_odd b m (m/2) (by omega) hb (by omega) (by omega) i hi w hw
    have e : 2*(m/2) = m-1 := by omega
    rw [e,Nat.add_comm (2*(m*b))] at h
    simp only [if_neg he,e,Nat.add_assoc (m-1-1)]
    exact odd_round hm (by have z : 0 < 2^i := Nat.pow_pos (by decide); omega) h

#print axioms lower_bound

/-- Locate the first power of two reaching h, stopping at the fuel limit. -/
def seek (h : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := seek h n
    if h ≤ 2^i then i else i+1

private theorem seek_spec (h n : Nat) :
    let i := seek h n
    i ≤ n ∧ (h ≤ 2^i ∨ i=n) ∧ ∀ j, j<i → 2^j < h := by
  induction n with
  | zero => simp [seek]
  | succ n ih =>
    obtain ⟨le,hit,prev⟩ := ih
    rw [seek];dsimp only
    split
    · next ok => exact ⟨by omega,Or.inl ok,prev⟩
    · next miss =>
      refine ⟨by omega,Or.inr (by omega),?_⟩
      intro j lt
      by_cases e : j = seek h n
      · rw [e]; omega
      · exact prev _ (by omega)

/-- For m ≥ 2 this is ceil(log₂(floor(m/2))). -/
def index (m : Nat) := seek (m/2) (m/2)

theorem index_spec (m : Nat) :
    index m ≤ m/2 ∧ m/2 ≤ 2^(index m) ∧ ∀ j, j<index m → 2^j < m/2 := by
  have grows : ∀ n : Nat, n < 2^n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  obtain ⟨bound,hit,prev⟩ := seek_spec (m/2) (m/2)
  refine ⟨bound,?_,prev⟩
  unfold index
  rcases hit with ok | e
  · exact ok
  · rw [e];exact Nat.le_of_lt (grows _)

theorem index_lt {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) : index m < b := by
  have := (index_spec m).1
  omega

private def term (b h i : Nat) := 2^i + (b-1-i)*h

/-- This is the finite difference 2^i−h without any truncated subtraction. -/
private theorem adjacent {b i : Nat} (h : Nat) (hi : i+1 < b) :
    term b h (i+1) + h = term b h i + 2^i := by
  unfold term
  have e : b-1-i = (b-1-(i+1))+1 := by omega
  rw [e,Nat.succ_mul,Nat.pow_succ]
  omega

private theorem minimum_term {b h i : Nat} (hi : i < b)
    (hit : h ≤ 2^i) (prev : ∀ j, j<i → 2^j < h) (j : Nat) (hj : j < b) :
    term b h i ≤ term b h j := by
  by_cases low : j ≤ i
  · have down : ∀ k, k ≤ i → term b h i ≤ term b h (i-k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl _
      | succ k ih =>
        intro hk
        have e := adjacent (b := b) (i := i-(k+1)) h (by omega)
        rw [show i-(k+1)+1 = i-k by omega] at e
        have := prev (i-(k+1)) (by omega)
        have old := ih (by omega)
        omega
    simpa only [Nat.sub_sub_self low] using down (i-j) (by omega)
  · have up : ∀ k, i+k < b → term b h i ≤ term b h (i+k) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.le_refl _
      | succ k ih =>
        intro hk
        have e := adjacent (b := b) (i := i+k) h hk
        have p := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right i k)
        have old := ih (by omega)
        rw [← Nat.add_assoc]
        omega
    rw [← Nat.add_sub_of_le (show i ≤ j by omega)] at hj ⊢
    exact up _ hj

/-- The threshold exponent gives the strongest of all these lower bounds.
    Floor division may create ties, so no uniqueness is asserted. -/
theorem optimal {b m i j : Nat} (hm : 2 ≤ m) (hb : m ≤ b)
    (hit : m/2 ≤ 2^i) (prev : ∀ t, t < i → 2^t < m/2) (hj : j < b) :
    lower b m j ≤ lower b m i := by
  have hi : i < b := by
    have idx := index_spec m
    by_cases lt : index m < i
    · have := prev _ lt
      omega
    · omega
  have z := minimum_term hi hit prev j hj
  unfold term at z
  have le : 2*(m/2)-1+2^i+(b-1-i)*(m/2) ≤ 2*(m/2)-1+2^j+(b-1-j)*(m/2) := by omega
  unfold lower
  apply Nat.sub_le_sub_left
  dsimp only
  split
  · exact le
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left m le)

theorem best {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b)
    (w : List (Fin b)) (hw : EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w) :
    lower b m (index m) ≤ w.length ∧ ∀ j, j < b → lower b m j ≤ lower b m (index m) :=
  ⟨lower_bound hm hb (index_lt hm hb) w hw,
    fun _ hj => optimal hm hb (index_spec m).2.1 (index_spec m).2.2 hj⟩

#print axioms index_spec
#print axioms optimal
#print axioms best
end Parity
