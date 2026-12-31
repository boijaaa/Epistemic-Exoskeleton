import Volume
import Integral
import Sign
noncomputable section
namespace Iut.Grid18
open NumberField Arakelov Source17 Scope17 Wall WallEquiv Joint Scout18 BlindB
open scoped Classical
variable (D : InitialThetaData.{0})

/-- A sufficient threshold independent of logQ, V and gap. -/
def threshold : ℝ :=
  (2*(D.ℓ:ℝ)) * (improved D + EE.guaranteed D) / (sFactor (nC D) - 1)

theorem threshold_le : threshold D ≤ ceiling312 D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (improved_le D)
    ((sandwich D).1.trans (sandwich D).2)) (by positivity)

theorem close (h : (dimF D:ℝ) * D.qPilot.logQ ≤ dimF D * threshold D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (target D 0).mpr
  rw [rest,conservation]
  exact ((mul_le_mul_iff_right₀ (dim_pos D)).mp h).trans (threshold_le D)

/-- Measurement certificate. The negative coefficients need no observations. -/
theorem grid312 (T : Finset ℕ) (hT : T.card = dimF D + 1) (U : ℕ → ℝ)
    (hU : ∀ i ∈ upperGrid T, finitePart D i ≤ U i)
    (cap : halfScore T U ≤ Real.exp ((dimF D:ℝ)*threshold D)) :
    Corollary312Variant (concreteVariantData D) :=
  close D (Real.exp_le_exp.mp ((reduced D T hT U hU).trans cap))

theorem arch_bound (T : Finset ℕ) (hT : T.card = dimF D + 1) (U : ℕ → ℝ)
    (hU : ∀ i ∈ upperGrid T, finitePart D i ≤ U i) (n : ℕ) :
    infinitePart D n ≤ Real.log (halfScore T U) - finitePart D n := by
  have h := reduced D T hT U hU
  have hx := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h
  linarith only [hx,total D n]

/-- This bound uses the positive finite observations only. -/
theorem positive_grid (T : Finset ℕ) (hT : T.card = dimF D + 1) (n : ℕ) :
    rest D n ≤ Real.log (halfScore T (finitePos D)) / dimF D := by
  have h := reduced D T hT (finitePos D) (fun i _ => part_le D i)
  rw [rest,conservation,le_div_iff₀ (dim_pos D), mul_comm]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h)).mpr h

theorem integer_grid (z : Model D) (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (cap : halfScore T (fun i => logN (D := D) (num z i)) ≤ Real.exp ((dimF D:ℝ)*threshold D)) :
    Corollary312Variant (concreteVariantData D) :=
  grid312 D T hT _ (fun i _ => (part_le D i).trans (finite_cap z i)) cap

theorem denominator312 (z : Model D)
    (cap : logN (D := D) (denom z) ≤ (dimF D:ℝ)*threshold D) :
    Corollary312Variant (concreteVariantData D) := by
  apply close
  rw [← total D 0]
  exact (signed_cap z 0).trans cap

theorem coordinate312 (z : Model D) (n : ℕ)
    (cap : archHeight z n ≤ (dimF D:ℝ)*threshold D) :
    Corollary312Variant (concreteVariantData D) := by
  apply close
  have h := (rest_le_positive D n).trans (joint_cap z n)
  rw [rest,conservation,le_div_iff₀ (dim_pos D),mul_comm] at h
  exact h.trans cap

/-- Exact decomposition of the remaining deficit. -/
theorem exact_test (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    Corollary312Variant (concreteVariantData D) ↔
      ∑ i ∈ T, Real.exp (finitePart D i) / divisor T i ≤ Real.exp ((dimF D:ℝ)*ceiling312 D) := by
  rw [← exact_score D T hT,Real.exp_le_exp, mul_le_mul_iff_right₀ (dim_pos D),
    target D 0, rest,conservation]

end Iut.Grid18
end
