import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two product formulae and a truncated count.
All sums use normalized weights.  The two zero divisibility statements,
support identification, and specialization to D are separate inputs.
-/
namespace Test18.Measure

open Finset

/-- A weighted count with multiplicities dominates the truncated count
times the minimum positive multiplicity. -/
theorem truncation {ι : Type*} (T : Finset ι) (a wt : ι → ℝ) (k : ℝ)
    (hw : ∀ i ∈ T, 0 ≤ wt i) (ha : ∀ i ∈ T, k ≤ a i) :
    k * (∑ i ∈ T, wt i) ≤ ∑ i ∈ T, a i * wt i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (hw i hi)

/-- Only the external poles with order below six can have a negative contribution. -/
theorem external {ι : Type*} (T : Finset ι) (a wt : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ wt i) :
    6 * (∑ i ∈ T, wt i) - (∑ i ∈ T, a i * wt i) ≤
      ∑ i ∈ T, max 0 (6 - a i) * wt i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hw i hi)

/-- M is the archimedean mean of log max(1728, |J|, |J-1728|).
u and v are the respective means of the two logarithms. -/
theorem arch {ι : Type*} (T : Finset ι) (a b wt : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ wt i) (hs : (∑ i ∈ T, wt i) = 1) :
    Real.log 1728 ≤
      6 * (∑ i ∈ T, wt i * max (Real.log 1728) (max (a i) (b i))) -
        2 * (∑ i ∈ T, wt i * a i) - 3 * (∑ i ∈ T, wt i * b i) := by
  have hc : (∑ i ∈ T, wt i * Real.log 1728) = Real.log 1728 := by
    rw [← Finset.sum_mul, hs, one_mul]
  calc
    Real.log 1728 = ∑ i ∈ T, wt i * Real.log 1728 := hc.symm
    _ ≤ _ := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i hi
      let m := max (Real.log 1728) (max (a i) (b i))
      have h₀ : Real.log 1728 ≤ m := le_max_left _ _
      have h₁ : a i ≤ m := (le_max_left _ _).trans (le_max_right _ _)
      have h₂ : b i ≤ m := (le_max_right _ _).trans (le_max_right _ _)
      linarith only [mul_le_mul_of_nonneg_left h₀ (hw i hi),
        mul_le_mul_of_nonneg_left h₁ (hw i hi), mul_le_mul_of_nonneg_left h₂ (hw i hi)]

/-- X,Y count pole orders on and off S.  Z,W count zero orders of J and J−1728.
R, R', R₀, R₁ truncate these four counts at multiplicity one. -/
theorem identity (X Y Z W R R' R₀ R₁ M u v : ℝ)
    (pf₀ : Z = X + Y + u) (pf₁ : W = X + Y + v) :
    6 * ((X + Y + M) - (R + R' + R₀ + R₁)) =
      (X - 6 * R) + (Y - 6 * R') + 2 * (Z - 3 * R₀) +
        3 * (W - 2 * R₁) + (6 * M - 2 * u - 3 * v) := by
  rw [pf₀, pf₁]
  ring

/-- No volume estimate is assumed. C is the external correction of 'external'. -/
theorem upper (X Y Z W R R' R₀ R₁ M u v C : ℝ)
    (pf₀ : Z = X + Y + u) (pf₁ : W = X + Y + v)
    (h₀ : 3 * R₀ ≤ Z) (h₁ : 2 * R₁ ≤ W) (he : 6 * R' - Y ≤ C)
    (ha : Real.log 1728 ≤ 6 * M - 2 * u - 3 * v) :
    X ≤ 6 * ((X + Y + M) - (R + R' + R₀ + R₁)) +
      6 * R + C - Real.log 1728 := by
  rw [identity X Y Z W R R' R₀ R₁ M u v pf₀ pf₁]
  linarith

end Test18.Measure
