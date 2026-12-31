import Pole
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})
def value (i : ℕ) := Real.exp (finitePos D i)
def mainValue := Real.exp ((dimF D:ℝ) * D.qPilot.logQ)
def whole (T : Finset ℕ) := ∑ i ∈ T, value D i / divisor T i
def raw (T : Finset ℕ) (r : ℕ → ℝ) :=
  ∑ i ∈ T, (if divisor T i < 0 then r i else value D i) / divisor T i
def rounding (T : Finset ℕ) (r : ℕ → ℝ) :=
  ∑ i ∈ T, if divisor T i < 0 then (value D i - r i) / (-divisor T i) else 0
def upper (T : Finset ℕ) (r : ℕ → ℝ) (M : Finset (FinitePlace D.F)) :=
  raw D T r / Real.exp (kept D M)
variable (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : ℕ → ℝ)
  (hr : ∀ i ∈ T, divisor T i < 0 → r i ≤ value D i) (M : Finset (FinitePlace D.F))
include hT in
theorem exact_raw :
    whole D T = Real.exp (loss D) * mainValue D := by
  rw [whole, mainValue, exact_score D T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [value, ← mul_div_assoc, ← Real.exp_add, finite_balance, add_sub_cancel]

theorem raw_split : raw D T r = whole D T + rounding D T r := by
  rw [raw, whole, rounding, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

include hr in
theorem rounding_nonneg : 0 ≤ rounding D T r := by
  refine Finset.sum_nonneg fun i hi => ?_
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr (hr i hi h)) (neg_nonneg.mpr h.le)
  · exact le_rfl

include hr in
theorem rounding_zero : rounding D T r = 0 ↔ ∀ i ∈ T, divisor T i < 0 → r i = value D i := by
  constructor
  · intro h i hi hh
    by_contra hn
    have hn' := lt_of_le_of_ne (hr i hi hh) hn
    have hp : 0 < rounding D T r := by
      apply Finset.sum_pos'
      · intro j hj
        split_ifs with hj'
        · exact div_nonneg (sub_nonneg.mpr (hr j hj hj')) (neg_nonneg.mpr hj'.le)
        · exact le_rfl
      · exact ⟨i,hi,by rw [if_pos hh]; exact div_pos (sub_pos.mpr hn') (neg_pos.mpr hh)⟩
    exact hp.ne' h
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    split_ifs with hh
    · simp [h i hi hh]
    · rfl

include hT in
theorem error_identity :
    upper D T r M = Real.exp (missed D M) * mainValue D +
      rounding D T r / Real.exp (kept D M) := by
  rw [upper, raw_split, exact_raw D T hT, ← decomposition D M, Real.exp_add]
  field_simp
include hT hr in
theorem comparison : mainValue D ≤ upper D T r M := by
  rw [error_identity D T hT]
  exact le_add_of_le_of_nonneg
    (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp_iff.mpr (missed_nonneg D M)))
    (div_nonneg (rounding_nonneg D T r hr) (Real.exp_pos _).le)

include hT hr in
theorem sharp :
    upper D T r M = mainValue D ↔
      poles D ⊆ M ∧ ∀ i ∈ T, divisor T i < 0 → r i = value D i := by
  rw [error_identity D T hT, ← full_iff, ← rounding_zero D T r hr]
  have hp : 0 < mainValue D := Real.exp_pos _
  have hm : kept D M = loss D ↔ missed D M = 0 := by
    rw [← decomposition D M, eq_comm, add_eq_right]
  rw [hm]
  constructor
  · intro h
    have he := div_nonneg (rounding_nonneg D T r hr) (Real.exp_pos (kept D M)).le
    have h0 : missed D M = 0 := by
      by_contra hn
      have ha := Real.one_lt_exp_iff.mpr (lt_of_le_of_ne (missed_nonneg D M) (Ne.symm hn))
      linarith only [h,he,mul_lt_mul_of_pos_right ha hp]
    rw [h0, Real.exp_zero, one_mul, add_eq_left] at h
    exact ⟨h0,(div_eq_zero_iff.mp h).resolve_right (Real.exp_pos _).ne'⟩
  · rintro ⟨h,k⟩
    simp [h,k]
end Iut.Pole19
end
