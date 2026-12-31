import Bridge
noncomputable section
namespace Iut.Joint
open NumberField Wall WallEquiv LocalTheory Origin BlindB
variable (D : InitialThetaData.{0})

/-- The fractional part is unchanged by integral variations in lattice depth. -/
theorem fractional_readout (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → EE.loc D p) :
    Int.fract (ind2Term D i p c / Real.log p) =
    Int.fract (rootRate D i p (c (InitialThetaData.distinguished (nC D) i))) := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  rw [ind2Term_exact, mul_div_cancel_right₀ _ hp, Int.fract_sub_intCast]

/-- Lift compatibility uses LANA's j-invariant identity. -/
theorem lifts (u v : FinitePlace D.F)
    (hu : u ∈ badPlacesOver D.F D.E D.VBad)
    (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (same : placeUnder (k := D.Fmod) u = placeUnder (k := D.Fmod) v) :
    (D.qOrder u hu : ℝ) / ramIdx D.F u = (D.qOrder v hv : ℝ) / ramIdx D.F v := by
  rw [D.qOrder_div_ramIdx u hu, D.qOrder_div_ramIdx v hv, same]

def residueAt (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  ∑ i : Fin (nC D), Int.fract (rootRate D i p w) * Real.log p

def residueSum (p : Nat.Primes) : ℝ :=
  ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * residueAt D p w

def residueMean : ℝ :=
  (∑ q ∈ D.badChars.attach, residueSum D ⟨q.val,D.badChars_prime _ q.property⟩) / nC D

theorem point_residue (p : Nat.Primes) (w : EE.loc D p) :
    (nC D : ℝ) * EE.allowance D p w ≤ residueAt D p w := by
  have hp := (Real.log_pos (show (1:ℝ) < p by exact_mod_cast p.2.one_lt)).le
  by_cases h : IsBadK D (sectPlace D.placeSect w)
  · have hh := (EE.above_bad D p w h).choose_spec
    rw [EE.allowance,dif_pos h, residueAt, ← Finset.sum_mul,← mul_assoc,← mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    refine (EE.carry_cost D p w _ hh.2 hh.1).trans ?_
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Int.fract
    rw [← show (EE.topDigit D i _ hh.1 : ℤ) = ⌊rootRate D i p w⌋ from
      EE.topDigit_eq D i p w _ hh.1 hh.2,Int.cast_natCast]
  · rw [EE.allowance,dif_neg h,mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Int.fract_nonneg _) hp

theorem residue_bounds (p : Nat.Primes) :
    (nC D : ℝ) * EE.primeBound D p ≤ residueSum D p ∧
    residueSum D p ≤ ∑ i : Fin (nC D), gapHullAt D i (.finite p) := by
  constructor
  · rw [EE.primeBound,Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (point_residue D p w) (weight_pos _ _ _).le
  · simp_rw [gapHullAt_single]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
      (Real.log_pos (by exact_mod_cast p.2.one_lt)).le
    unfold Int.fract
    exact sub_le_sub_left (Int.cast_le.mpr (rootDepth_bounds D i p w).2) _

theorem sandwich : EE.guaranteed D ≤ residueMean D ∧ residueMean D ≤ gap D := by
  have hp : (0:ℝ) < nC D := by exact_mod_cast nC_pos D
  constructor
  · rw [residueMean, le_div_iff₀ hp,mul_comm,EE.guaranteed,Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => (residue_bounds D _).1
  · rw [residueMean,gap_eq]
    simp_rw [EE.gap_finite]
    rw [Finset.sum_comm (s := Finset.univ) (t := D.badChars.attach)]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ =>
      (residue_bounds D _).2) hp.le

theorem residue312
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ jointBudget D + residueMean D) :
    Corollary312Variant (concreteVariantData D) := by
  rw [variant_iff_depth, meanDepth_eq]
  linarith only [h,joint_volume D,(sandwich D).2]

/-- Exactly the additional terms available above the sufficient bound. -/
def excess : ℝ := meanLabels D * (finiteMass D - (2/5) * (mass D + (5/4)*Real.log 2)) +
    (archMean D - meanLabels D * Real.log Real.pi) + (gap D - residueMean D)

theorem excess_nonneg : 0 ≤ excess D := by
  exact add_nonneg (add_nonneg (mul_nonneg (by unfold meanLabels; positivity)
    (sub_nonneg.mpr (finite_lower D))) (sub_nonneg.mpr (arch_bounds D).1))
    (sub_nonneg.mpr (sandwich D).2)

theorem exact312 :
    Corollary312Variant (concreteVariantData D) ↔
    (sFactor (nC D) - 1) * D.qPilot.absLogQ - jointBudget D - residueMean D ≤ excess D := by
  rw [BlindB.variant_iff]
  unfold jointBudget excess meanLabels
  constructor <;> intro h <;> linarith only [h]
end Iut.Joint
end
#print axioms Iut.Joint.fractional_readout
#print axioms Iut.Joint.lifts
#print axioms Iut.Joint.sandwich
#print axioms Iut.Joint.residue312
#print axioms Iut.Joint.excess_nonneg
#print axioms Iut.Joint.exact312
