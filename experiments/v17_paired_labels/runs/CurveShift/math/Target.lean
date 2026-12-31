import Primes
noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17 Origin
open scoped Classical
variable (D : InitialThetaData.{0})

def ceiling312 : ℝ :=
  (2 * (D.ℓ:ℝ)) * (logVol D (hullOf D (vcI D)) + gap D) / (sFactor (nC D) - 1)

theorem target (n : ℕ) :
    Corollary312Variant (concreteVariantData D) ↔ rest D n ≤ ceiling312 D := by
  have hl : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
  have hs := sub_pos.mpr D.one_lt_wallS
  rw [rest, conservation, ceiling312, le_div_iff₀ hs]
  have eq : D.qPilot.logQ = D.qPilot.absLogQ * (2 * (D.ℓ:ℝ)) := by
    rw [QPilotData.absLogQ, div_mul_cancel₀ _ (by positivity)]
  rw [eq, mul_right_comm, mul_comm (2 * (D.ℓ:ℝ)), mul_le_mul_iff_left₀
    (show (0:ℝ) < 2 * D.ℓ by positivity),variant_iff_depth,meanDepth_eq]
  constructor <;> intro h <;> linarith only [h]

def exteriorPositive (n : ℕ) : ℝ :=
  ((∑ᶠ w, max (outside D n w) 0) + ∑ v, max (arch D n v) 0) / Module.finrank ℚ D.F

theorem rest_le_positive (n : ℕ) : rest D n ≤ exteriorPositive D n := by
  have hs : (Function.support (fun w => max (outside D n w) 0)).Finite := by
    refine (outside_finite D n).subset ?_
    intro w hw h
    exact hw (by dsimp only; rw [h, max_self])
  exact div_le_div_of_nonneg_right (add_le_add
    (finsum_le_finsum' (outside_finite D n) hs (fun w => le_max_left _ _))
    (Finset.sum_le_sum fun v _ => le_max_left _ _)) (Nat.cast_nonneg _)

/-- A sufficient test involving the unselected and infinite places
and the mass of the selected support, with no outside overshoot assumed small
unless the displayed inequality is independently established. -/
theorem exterior_test (n : ℕ)
    (h : exteriorPositive D n ≤ 12/5 * mass D + 3 * Real.log 2 + 6 * Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) := by
  have hb := (rest_le_positive D n).trans h
  rw [rest, conservation] at hb
  have hu : 2 * (nC D : ℝ) + 1 = D.ℓ := by
    have hp : D.ℓ.Prime := D.prime.ℓ_prime
    have h5 : 5 ≤ D.ℓ := D.prime.five_le
    obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
    exact_mod_cast (show 2*nC D + 1 = D.ℓ by unfold nC; omega)
  have hq := Wall.absLogQ_pos D
  have hv : D.qPilot.logQ = D.qPilot.absLogQ * (2 * (D.ℓ:ℝ)) := by
    have hp : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
    rw [QPilotData.absLogQ,div_mul_cancel₀ _ (by positivity)]
  have hq' : 0 ≤ D.qPilot.logQ := by rw [hv]; positivity
  have hi := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ((nC D:ℝ)+3)/12 by positivity)
  apply residue312 D
  refine le_trans ?_ (le_add_of_nonneg_right
    ((EE.guaranteed_pos D).le.trans (sandwich D).1))
  unfold jointBudget
  rw [sFactor_eq (nC_pos D),hu]
  rw [hv] at hi hq'
  linarith only [hi,hq',hq]

end Iut.Scope17
end
#print axioms Iut.Scope17.target
#print axioms Iut.Scope17.exterior_test
#print axioms Iut.InitialThetaData.qOrder_conjugate17
#print axioms Iut.InitialThetaData.ell_dvd_relative17
#print axioms Iut.Scope17.unit_step
#print axioms Iut.Scope17.rest_le_positive
