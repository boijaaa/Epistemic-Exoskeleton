import Iut.Arakelov.QPilot
import Iut.WallEquiv.Gap

namespace Iut.Source17
open NumberField Arakelov Wall WallEquiv

noncomputable section
variable (D : InitialThetaData.{0})

/-- All translates by natural numbers have the same pole at a selected bad place. -/
theorem translated_norm (n : ℕ) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    ‖FinitePlace.embedding w.maximalIdeal (D.E.j - n)‖ =
      ‖((D.tateParam w hw).q : localCompletion w)‖⁻¹ := by
  have hj := (D.tateParam w hw).norm_tateJ (twelve_ne_zero w)
  rw [D.tateParam_tateJ w hw] at hj
  have ht : ‖-(n : localCompletion w)‖ < ‖FinitePlace.embedding w.maximalIdeal D.E.j‖ := by
    rw [norm_neg, hj]
    exact (IsUltrametricDist.norm_natCast_le_one (localCompletion w) n).trans_lt
      ((one_lt_inv₀ (D.tateParam w hw).norm_q_pos).mpr (D.tateParam w hw).norm_lt_one)
  rw [map_sub, map_natCast, sub_eq_add_neg,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne', max_eq_left ht.le, hj]

theorem translated_ne_zero (n : ℕ) : D.E.j - n ≠ 0 := by
  obtain ⟨w, hw⟩ := D.badFinset_nonempty
  have h := translated_norm D n w (D.qPilot.mem_bad hw)
  intro hz
  rw [hz, map_zero, norm_zero] at h
  exact (inv_pos.mpr (D.tateParam w (D.qPilot.mem_bad hw)).norm_q_pos).ne' h.symm

open scoped Classical in
def outside (n : ℕ) (w : FinitePlace D.F) : ℝ :=
  if w ∈ badPlacesOver D.F D.E D.VBad then 0 else -Real.log (w (D.E.j - n))

def arch (n : ℕ) (v : InfinitePlace D.F) : ℝ :=
  -((v.mult : ℝ) * Real.log (v (D.E.j - n)))

def shifted (n : ℕ) : ArithLineBundle D.F :=
  (qDivisor D).mul (ArithLineBundle.principal _ (translated_ne_zero D n))

theorem shifted_fin (n : ℕ) (w : FinitePlace D.F) :
    (shifted D n).finDeg w = outside D n w := by
  classical
  rw [shifted, ArithLineBundle.finDeg_mul, outside]
  by_cases hw : w ∈ badPlacesOver D.F D.E D.VBad
  · rw [if_pos hw]
    simp only [ArithLineBundle.finDeg, qDivisor, dif_pos hw,
      ArithLineBundle.principal, translated_norm D n w hw, Real.log_inv]
    ring
  · rw [if_neg hw, ArithLineBundle.finDeg_principal]
    simp [ArithLineBundle.finDeg, qDivisor, dif_neg hw]

theorem shifted_inf (n : ℕ) (v : InfinitePlace D.F) :
    (shifted D n).infDeg v = arch D n v := by
  simp [shifted, ArithLineBundle.infDeg, ArithLineBundle.mul, qDivisor,
    ArithLineBundle.principal, arch]

theorem outside_finite (n : ℕ) : (Function.support (outside D n)).Finite := by
  rw [← show (shifted D n).finDeg = outside D n from funext (shifted_fin D n)]
  exact (shifted D n).finite_support_finDeg

/-- The same normalized mass is obtained for every shift n. -/
theorem conservation (n : ℕ) :
    ((∑ᶠ w, outside D n w) + ∑ v, arch D n v) / Module.finrank ℚ D.F =
      D.qPilot.logQ := by
  have h : (shifted D n).degNorm = D.qPilot.logQ := by
    rw [shifted, ArithLineBundle.degNorm_mul_principal, degNorm_qDivisor]
  simpa only [ArithLineBundle.degNorm, ArithLineBundle.deg, shifted_fin, shifted_inf] using h

/-- It suffices to bound the translated records away from the chosen bad places.
    G can be any certified lower bound on the actual gap, including zero. -/
theorem variant_of_caps (n : ℕ) (B : FinitePlace D.F → ℝ)
    (A : InfinitePlace D.F → ℝ) (G : ℝ)
    (hB : (Function.support B).Finite)
    (hf : ∀ w, outside D n w ≤ B w) (ha : ∀ v, arch D n v ≤ A v)
    (hg : G ≤ gap D)
    (hc : (sFactor (nC D) - 1) *
      (((∑ᶠ w, B w) + ∑ v, A v) / Module.finrank ℚ D.F / (2 * (D.ℓ : ℝ))) ≤
      logVol D (hullOf D (vcI D)) + G) :
    Corollary312Variant (concreteVariantData D) := by
  have hq : D.qPilot.absLogQ ≤
      ((∑ᶠ w, B w) + ∑ v, A v) / Module.finrank ℚ D.F / (2 * (D.ℓ : ℝ)) := by
    rw [QPilotData.absLogQ, ← conservation D n]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add (finsum_le_finsum' (outside_finite D n) hB hf)
        (Finset.sum_le_sum fun v _ => ha v)) (Nat.cast_nonneg _)) (by positivity)
  have hs : 0 ≤ sFactor (nC D) - 1 := sub_nonneg.mpr D.one_lt_wallS.le
  have h := (mul_le_mul_of_nonneg_left hq hs).trans hc
  rw [gap_eq_rhs_add] at hg
  apply (variant_iff_le_rhs D).mpr
  linarith only [h, hg]

end
end Iut.Source17
