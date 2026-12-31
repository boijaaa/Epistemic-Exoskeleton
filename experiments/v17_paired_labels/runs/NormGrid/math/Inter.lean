import CurveShift
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace Iut.Grid18
open NumberField Arakelov Source17 Scope17 Wall WallEquiv Joint
open scoped Classical
variable (D : InitialThetaData.{0})

abbrev dimF : ℕ := Module.finrank ℚ D.F
theorem dim_pos : 0 < (dimF D : ℝ) := by
  exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ D.F)

def finitePart (n : ℕ) : ℝ := ∑ᶠ w, outside D n w
def infinitePart (n : ℕ) : ℝ := ∑ v, arch D n v

theorem total (n : ℕ) :
    finitePart D n + infinitePart D n = (dimF D : ℝ) * D.qPilot.logQ := by
  rw [mul_comm]
  exact (div_eq_iff (dim_pos D).ne').mp (conservation D n)

def normValue (n : ℕ) : ℝ := (Algebra.norm ℚ ((n : D.F) - D.E.j) : ℝ)

theorem normValue_ne (n : ℕ) : normValue D n ≠ 0 := by
  have h : (n:D.F) - D.E.j ≠ 0 :=
    sub_ne_zero.mpr (sub_ne_zero.mp (translated_ne_zero D n)).symm
  unfold normValue
  exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h

theorem inf_norm (n : ℕ) : infinitePart D n = -Real.log |normValue D n| := by
  let x := (n:D.F) - D.E.j
  have hx : x ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (translated_ne_zero D n)).symm
  rw [infinitePart, normValue, ← ArithLineBundle.sum_infDeg_principal x hx]
  refine Finset.sum_congr rfl fun v _ => ?_
  change -(v.mult * Real.log (v (D.E.j - n))) = -(v.mult * Real.log (v x))
  have he : v x = v (D.E.j - n) := by
    rw [show x = -(D.E.j - n) by unfold x; abel]
    exact v.1.map_neg _
  rw [he]

theorem sample (n : ℕ) :
    Real.exp (finitePart D n) = Real.exp ((dimF D:ℝ)*D.qPilot.logQ) * |normValue D n| := by
  have ha := total D n
  rw [inf_norm] at ha
  rw [show finitePart D n = (dimF D:ℝ)*D.qPilot.logQ + Real.log |normValue D n| by linarith only [ha],
      Real.exp_add,Real.exp_log (abs_pos.mpr (normValue_ne D n))]

def divisor (T : Finset ℕ) (i : ℕ) : ℝ := ∏ j ∈ T.erase i, ((i:ℝ)-j)

theorem interpolation (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    (1:ℝ) = ∑ i ∈ T, normValue D i / divisor T i := by
  let f := Algebra.lmul ℚ D.F D.E.j
  have hm := LinearMap.charpoly_monic f
  have hd : (T.card : WithBot ℕ) = f.charpoly.degree + 1 := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, LinearMap.charpoly_natDegree, hT]
    norm_cast
  have hj : Set.InjOn (fun i : ℕ => (i:ℚ)) ↑T := Nat.cast_injective.injOn
  have h := Lagrange.leadingCoeff_eq_sum hj hd
  rw [hm.leadingCoeff] at h
  have hc := congrArg (fun x : ℚ => (x:ℝ)) h
  simp only [Rat.cast_one,Rat.cast_sum,Rat.cast_div,Rat.cast_prod,Rat.cast_sub,Rat.cast_natCast] at hc
  refine hc.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [LinearMap.eval_charpoly, normValue, Algebra.norm_apply, map_sub (Algebra.lmul ℚ D.F),
    map_natCast (Algebra.lmul ℚ D.F), map_natCast (algebraMap ℚ (Module.End ℚ D.F)),divisor]

def score (T : Finset ℕ) (U : ℕ → ℝ) : ℝ := ∑ i ∈ T, Real.exp (U i) / |divisor T i|

theorem score_upper (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (U : ℕ → ℝ) (hU : ∀ i ∈ T, finitePart D i ≤ U i) :
    Real.exp ((dimF D:ℝ)*D.qPilot.logQ) ≤ score T U := by
  have h := Finset.abs_sum_le_sum_abs (fun i => normValue D i / divisor T i) T
  rw [← interpolation D T hT,abs_one] at h
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos ((dimF D:ℝ)*D.qPilot.logQ)).le
  rw [mul_one, Finset.mul_sum] at h'
  apply h'.trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_div, ← mul_div_assoc, ← sample]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hU i hi)) (abs_nonneg _)

end Iut.Grid18
end
