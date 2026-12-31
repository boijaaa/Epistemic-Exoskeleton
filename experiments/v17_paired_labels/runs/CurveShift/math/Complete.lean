import Scope

noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17
open scoped Classical
variable (D : InitialThetaData.{0})

def rest (n : ℕ) : ℝ :=
  ((∑ᶠ w, outside D n w) + ∑ v, arch D n v) / Module.finrank ℚ D.F

/-- Cost per unit k, in the unscaled logQ convention. -/
def cost (w : Selected D) : ℝ :=
  D.qPilot.weight w.val * step D w * Real.log (residueChar w.val)

theorem cost_pos (w : Selected D) : 0 < cost D w :=
  mul_pos (mul_pos (D.qPilot.weight_pos _ w.property) (by exact_mod_cast step_pos D w))
    (Real.log_pos (by exact_mod_cast (residueChar_prime w.val).one_lt))

variable (Y : InitialThetaData.{0})

/-- Comparison requires explicit matching of all selected places and weights.
The fields can differ. No pairing is asserted to exist for arbitrary inputs. -/
structure Match (k : Selected D → ℕ) (f : Selected D ≃ Selected Y) : Prop where
  level : Y.ℓ = D.ℓ
  weights : ∀ w, Y.qPilot.weight (f w).val = D.qPilot.weight w.val
  primes : ∀ w, residueChar (f w).val = residueChar w.val
  orders : ∀ w, order Y (f w) = moved D w (k w)

variable {D Y} {k : Selected D → ℕ} {f : Selected D ≃ Selected Y}

theorem Match.sieve (h : Match D Y k f) (w : Selected D) :
    3 ∣ ramIdx D.F w.val * k w := by
  rw [← shift_test, ← h.orders]
  exact six Y _

theorem logQ_sum (D : InitialThetaData.{0}) : D.qPilot.logQ =
    ∑ w : Selected D, D.qPilot.weight w.val * (order D w : ℝ) * Real.log (residueChar w.val) := by
  rw [QPilotData.logQ, Finset.attach_eq_univ]
  rfl

theorem Match.balance (h : Match D Y k f) (n m : ℕ) :
    rest Y m - rest D n = ∑ w, cost D w * (k w : ℝ) := by
  rw [rest, rest, conservation, conservation, logQ_sum Y,logQ_sum D,
    ← Equiv.sum_comp f, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h.orders,h.weights,h.primes, moved,cost]
  push_cast
  ring

theorem Match.at_each (h : Match D Y k f) (n m : ℕ) (w : Selected D) :
    (k w : ℝ) ≤ (rest Y m - rest D n) / cost D w := by
  rw [le_div_iff₀ (cost_pos D w),h.balance,mul_comm]
  exact Finset.single_le_sum (fun x _ => mul_nonneg (cost_pos D x).le
    (Nat.cast_nonneg _)) (Finset.mem_univ w)

theorem Match.no_increase (h : Match D Y k f) {n m : ℕ} (hr : rest Y m ≤ rest D n) :
    ∀ w, k w = 0 := by
  intro w
  have hk : (k w : ℝ) ≤ 0 := le_trans (h.at_each n m w)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (cost_pos D w).le)
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hk)

theorem Match.transfer_iff (h : Match D Y k f) (n : ℕ) :
    Corollary312Variant (concreteVariantData Y) ↔
    (sFactor (nC Y) - 1) * ((rest D n + ∑ w, cost D w * (k w : ℝ)) / (2 * (D.ℓ : ℝ))) ≤
      logVol Y (hullOf Y (vcI Y)) + gap Y := by
  rw [← h.balance n 0, add_sub_cancel, rest, conservation, ← h.level,
    ← QPilotData.absLogQ, variant_iff_depth, meanDepth_eq]
  constructor <;> intro hh <;> linarith only [hh]

theorem outside_sufficient (D : InitialThetaData.{0}) (n : ℕ)
    (h : (sFactor (nC D) - 1) * (rest D n / (2 * (D.ℓ:ℝ))) ≤
      jointBudget D + residueMean D) :
    Corollary312Variant (concreteVariantData D) := by
  rw [rest,conservation] at h
  exact residue312 D h
end Iut.Scope17
end
#print axioms Iut.Scope17.Match.sieve
#print axioms Iut.Scope17.Match.balance
#print axioms Iut.Scope17.Match.at_each
#print axioms Iut.Scope17.Match.no_increase
#print axioms Iut.Scope17.Match.transfer_iff
#print axioms Iut.Scope17.outside_sufficient
