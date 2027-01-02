import Parity

/-! Arithmetic consequences of the improved bound on the number of groups.
    The hypotheses on G are the combinatorial input, not a formalization
    of the proof that rigid partitions satisfy that bound. -/
namespace BoundaryArithmetic

def E (b k : Nat) : Nat :=
  (2*k*b + k*b - k*(k-1)/2 + b +
    (if b = 41 ∧ k = 20 then 1 else if b = 42 ∧ k = 20 then 0 else 2)) / 3

/-- From exponent 6 onwards, powers of two outgrow the linear term. -/
private theorem exp_aux (j : Nat) : 6*(j+6) ≤ 2^(j+5) + 6 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j.succ+5 = (j+5)+1 by omega, Nat.pow_succ]
    omega

private theorem large_k {k i : Nat} (hk : 21 ≤ k) (hit : k ≤ 2^i)
    (prev : ∀ j, j < i → 2^j < k) :
    3*(i*k) + 7 < k*(k-1)/2 + 3*2^i + k := by
  have hi : 5 ≤ i := by
    by_cases hh : 5 ≤ i
    · exact hh
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 4 by omega)
    omega
  by_cases hi5 : i = 5
  · subst i
    have h := Nat.mul_le_mul_left (k-21) (show 20 ≤ k-1 by omega)
    have eq : (k-21)*(k-1) + 21*(k-1) = k*(k-1) := by
      rw [← Nat.add_mul, show k-21+21 = k by omega]
    omega
  · have h := exp_aux (i-6)
    rw [show i-6+6 = i by omega, show i-6+5 = i-1 by omega] at h
    have hp := prev (i-1) (by omega)
    have he := Nat.mul_le_mul_right k (show 6*i ≤ (k-1)+6 by omega)
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_comm (k-1) k] at he
    omega

/-- The new even group cap lies strictly below the old even cap. -/
theorem cap_lt {b k i : Nat} (hb : 41 ≤ b) (hk : k = (b-1)/2)
    (hit : k ≤ 2^i) (prev : ∀ j, j < i → 2^j < k) (hi : i < b) :
    E b k < 2*k - 1 + 2^i + (b-1-i)*k := by
  by_cases hs : k = 20
  · have hi5 : i = 5 := by
      by_cases low : i ≤ 4
      · have := Nat.pow_le_pow_right (n := 2) (by decide) low
        omega
      · by_cases high : 5 < i
        · have := prev 5 high
          omega
        · omega
    subst i
    subst k
    rcases (show b = 41 ∨ b = 42 by omega) with rfl | rfl <;> decide
  · have hl := large_k (show 21 ≤ k by omega) hit prev
    have he : (b-1-i)*k + i*k + k = k*b := by
      rw [← Nat.add_mul, ← Nat.succ_mul, Nat.mul_comm k b,
        show (b-1-i+i).succ = b by omega]
    have h0 := Nat.mul_le_mul_left k (show k-1 ≤ b by omega)
    unfold E
    rw [Nat.mul_assoc]
    split
    · omega
    · split <;> omega

/-- The arithmetic step for all bases b ≥ 41 with multiplier b−1. -/
theorem strict {b m G L : Nat} (hb : 41 ≤ b) (hm : m = b - 1)
    (hG : if m % 2 = 0 then G ≤ E b (m / 2) else (m - 1) * G ≤ m * E b (m / 2))
    (hL : 1 + 2 * m * b ≤ L + G) :
    Parity.lower b m (Parity.index m) < L := by
  let k := m/2
  let i := Parity.index m
  let C := 2*k - 1 + 2^i + (b-1-i)*k
  have hspec := Parity.index_spec m
  have hi : i < b := by unfold i; omega
  have hk : k = (b-1)/2 := by unfold k; omega
  have hcap : E b k < C := cap_lt hb hk hspec.2.1 hspec.2.2 hi
  have hpow : 2^i ≤ 2*k := by
    by_cases hi0 : i = 0
    · rw [hi0]; omega
    · have hh : 2^(i-1) < k := hspec.2.2 (i-1) (by omega)
      calc
        2^i = 2^(i-1) * 2 := by
          rw [← Nat.pow_succ, show (i-1).succ = i by omega]
        _ ≤ 2*k := by omega
  have hC : C ≤ m*b := by
    have h1 := Nat.mul_le_mul_right k (show b-1-i ≤ b by omega)
    rw [Nat.mul_comm b k] at h1
    have h2 := Nat.mul_le_mul_left k (show 4 ≤ b by omega)
    have h3 := Nat.mul_le_mul_right b (show 2*k ≤ m by omega)
    rw [Nat.mul_assoc] at h3
    unfold C
    omega
  change 1+2*m*b - (if m%2=0 then C else m*C/(m-1)) < L
  change (if m % 2 = 0 then G ≤ E b k else (m - 1) * G ≤ m * E b k) at hG
  rw [Nat.mul_assoc] at hL ⊢
  by_cases he : m%2=0
  · rw [if_pos he] at hG ⊢
    omega
  · rw [if_neg he] at hG ⊢
    have hpos : 0 < m-1 := by omega
    have hstep := Nat.mul_le_mul_left m (show E b k + 1 ≤ C by omega)
    rw [Nat.mul_succ] at hstep
    have hgt : G+1 ≤ m*C/(m-1) := by
      apply (Nat.le_div_iff_mul_le hpos).mpr
      rw [Nat.mul_comm, Nat.mul_succ]
      omega
    have hbd := Nat.mul_le_mul_right C (show m ≤ 2*(m-1) by omega)
    rw [Nat.mul_assoc, Nat.mul_comm (m-1) C, ← Nat.mul_assoc] at hbd
    have hup : m*C/(m-1) ≤ 2*C := by
      by_cases h : m*C/(m-1) ≤ 2*C
      · exact h
      · have ht := Nat.mul_lt_mul_of_pos_right (show 2*C < m*C/(m-1) by omega) hpos
        exact (Nat.not_le_of_lt ht (Nat.le_trans (Nat.div_mul_le_self _ _) hbd)).elim
    omega

theorem at41 {G L : Nat} (hG : G ≤ E 41 20)
    (hL : 1 + 2 * 40 * 41 ≤ L + G) : 2511 ≤ L := by
  rw [show E 41 20 = 770 by decide] at hG
  omega

theorem at42 {G L : Nat} (hG : 40 * G ≤ 41 * E 42 20)
    (hL : 1 + 2 * 41 * 42 ≤ L + G) : 2636 ≤ L := by
  rw [show E 42 20 = 790 by decide] at hG
  omega

theorem at42_even {G L : Nat} (hG : G ≤ E 42 20)
    (hL : 1 + 2 * 40 * 42 ≤ L + G) : 2571 ≤ L := by
  rw [show E 42 20 = 790 by decide] at hG
  omega

/-- Values of the previously certified bounds, before the strict improvement. -/
theorem original_values :
    Parity.lower 41 40 (Parity.index 40) = 2510 ∧
    Parity.lower 42 40 (Parity.index 40) = 2570 ∧
    Parity.lower 42 41 (Parity.index 41) = 2635 := by decide

#print axioms original_values
#print axioms strict
#print axioms at41
#print axioms at42
#print axioms at42_even
end BoundaryArithmetic
