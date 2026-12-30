import any_base

/-!
v0.15 §4. Integer error bounds for the shortest word.
The lower bound has no construction hypothesis. For the upper bound
we take the length estimate in §4 as input and isolate its arithmetic.
The final inequality also applies when m varies with b.
-/
set_option autoImplicit false
namespace Asymptotic
open Multiplication

variable {m b n : Nat}

private theorem remove_two (h b : Nat) (hb : 2 ≤ b) :
    (b - 1 - 1) * h + 2*h = b*h := by
  rw [← Nat.add_mul, show b-1-1+2=b by omega]

/-- Every sufficient word has at least (3mb-1)/2 digits. -/
theorem lower (hm : 2 ≤ m) (hb : m ≤ b) {w : List (Fin b)}
    (hw : EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w) :
    3*m*b ≤ 2*w.length+1 := by
  let h := m/2
  have hpos : 1 ≤ h := by unfold h; omega
  have even_odd : m = 2*h ∨ m = 2*h+1 := by unfold h; omega
  rw [Nat.mul_assoc]
  have two := remove_two h b (by omega)
  rcases even_odd with e | e
  · have p := times_lower_even b m h (by omega) hb e 1 (by omega) w hw
    have eq : m*b = 2*(b*h) := by
      rw [e,Nat.mul_assoc,Nat.mul_comm h b]
    omega
  · have p := times_lower_odd b m h (by omega) hb e hpos 1 (by omega) w hw
    have er : 2^1+(b-1-1)*h-1 = 1+(b-1-1)*h := by omega
    rw [er,Nat.mul_sub_left_distrib] at p
    have p' := Nat.sub_le_iff_le_add.mp p
    have eq : m * (1+(b-1-1)*h) + 2*h*m = m + h*(m*b) := by
      calc
        _ = m*(1+(b-1-1)*h+2*h) := by
          rw [Nat.mul_comm (2*h) m, ← Nat.mul_add]
        _ = m*(1+b*h) := by rw [Nat.add_assoc 1, two]
        _ = _ := by rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc m b,Nat.mul_comm (m*b)]
    rw [Nat.mul_add (2*h) w.length m, ← Nat.add_assoc, Nat.add_right_comm, eq] at p'
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 h w.length] at p'
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h from hpos)
    rw [Nat.mul_left_comm h 3,Nat.mul_add h,Nat.mul_left_comm h 2,Nat.mul_one]
    rw [Nat.mul_assoc 2 h, Nat.mul_left_comm h 2] at p'
    omega


/-- Integer form of the universal construction estimate. Even the
rounding error from dividing the new positions by two is harmless. -/
theorem upper_error (hm : 2 ≤ m)
    (upper : let a := m+(b-m)%(2*m); n ≤ 1+2*m*b-m-m*((b-a)/2)) :
    2*n ≤ 3*m*b+3*m*m := by
  let a := m+(b-m)%(2*m)
  let q := (b-a)/2
  have small : a < 3*m := by
    have := Nat.mod_lt (b-m) (show 0 < 2*m by omega)
    unfold a
    omega
  have h : b ≤ 3*m+2*q := by unfold q; omega
  have mul := Nat.mul_le_mul_left m h
  rw [Nat.mul_add, Nat.mul_left_comm m 3, Nat.mul_left_comm m 2] at mul
  change n ≤ 1+2*m*b-m-m*q at upper
  rw [Nat.mul_assoc 2 m b] at upper
  rw [Nat.mul_assoc 3 m b,Nat.mul_assoc 3 m m]
  omega

/-- A two-sided estimate for the minimum, conditional on the construction
bound. The lower estimate is valid already for any sufficient word. -/
theorem bounds (hm : 2 ≤ m) (hb : m ≤ b)
    (short : Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) n)
    (upper : let a := m+(b-m)%(2*m); n ≤ 1+2*m*b-m-m*((b-a)/2)) :
    3*m*b ≤ 2*n+1 ∧ 2*n ≤ 3*m*b+3*m*m := by
  obtain ⟨w,hw,h⟩ := short.2
  exact ⟨hw ▸ lower hm hb h,upper_error hm upper⟩

/-- No real-number library is required: for d > 0 the ratio n/(m*b)
lies within 1/(2d) of 3/2 once b ≥ 3dm. -/
theorem convergence (hm : 2 ≤ m) (hb : m ≤ b)
    (short : Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) n)
    (upper : let a := m+(b-m)%(2*m); n ≤ 1+2*m*b-m-m*((b-a)/2))
    (d : Nat) (_hd : 0 < d) (large : 3*d*m ≤ b) :
    d * (↑(2*n) - (↑(3*m*b) : Int)).natAbs ≤ m*b := by
  obtain ⟨lo,hi⟩ := bounds hm hb short upper
  have full : 1 ≤ 3*m*m := by
    have := Nat.mul_le_mul (show 1 ≤ 3*m by omega) (show 1 ≤ m by omega)
    omega
  have e : (↑(2*n) - (↑(3*m*b) : Int)).natAbs ≤ 3*m*m := by omega
  calc
    _ ≤ d * (3*m*m) := Nat.mul_le_mul_left d e
    _ = m * (3*d*m) := by
      rw [Nat.mul_comm (3*m) m,Nat.mul_left_comm d m,← Nat.mul_assoc d 3 m,Nat.mul_comm d 3]
    _ ≤ m*b := Nat.mul_le_mul_left m large

#print axioms lower
#print axioms upper_error
#print axioms bounds
#print axioms convergence

end Asymptotic

