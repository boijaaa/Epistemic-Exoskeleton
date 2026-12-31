import Residue
import Selected
noncomputable section
namespace Iut.Joint
open Wall WallEquiv LocalTheory
variable (D : InitialThetaData.{0})

/-- Improvement at a single bad residual characteristic. -/
def increment (q : ↥D.badChars) : ℝ :=
  let p : Nat.Primes := ⟨q.val,D.badChars_prime _ q.property⟩
  residueSum D p / nC D - EE.primeBound D p

theorem increment_nonneg (q : ↥D.badChars) : 0 ≤ increment D q := by
  unfold increment
  dsimp only
  rw [sub_nonneg,le_div_iff₀ (by exact_mod_cast nC_pos D),mul_comm]
  exact (residue_bounds D _).1

def allowanceOn (S : Finset ↥D.badChars) : ℝ :=
  EE.guaranteed D + ∑ q ∈ S, increment D q

theorem all_positions : allowanceOn D D.badChars.attach = residueMean D := by
  unfold allowanceOn increment
  dsimp only
  rw [Finset.sum_sub_distrib,← Finset.sum_div]
  unfold residueMean EE.guaranteed
  ring

theorem more_positions : Monotone (allowanceOn D) := by
  intro a b h
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
      (fun q _ _ => increment_nonneg D q))

/-- A certificate can stop at any collection of rational primes. -/
theorem subset312 (S : Finset ↥D.badChars)
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ jointBudget D + allowanceOn D S) :
    Corollary312Variant (concreteVariantData D) := by
  apply residue312 D
  rw [← all_positions]
  exact h.trans (add_le_add le_rfl (more_positions D (show S ⊆ D.badChars.attach from
    fun q _ => Finset.mem_attach _ _)))

namespace Selected

theorem cover : ∀ j : Fin 16, ∃ r : Fin rows, j.val+1 ∈ block r := by decide +kernel

/-- A bucket holds any number of bad characteristics, possibly none.
The union is taken before computing the sum so overlaps are not counted twice. -/
def requested (slot : ↥D.badChars → Fin 16) (R : Finset (Fin rows)) :=
  D.badChars.attach.filter fun q => ∃ r ∈ R, (slot q).val + 1 ∈ block r

theorem full_request (slot : ↥D.badChars → Fin 16) :
    requested D slot Finset.univ = D.badChars.attach := by
  apply Finset.filter_true_of_mem
  intro q _
  obtain ⟨r,hr⟩ := cover (slot q)
  exact ⟨r,Finset.mem_univ _,hr⟩

theorem masked312 (slot : ↥D.badChars → Fin 16) (R : Finset (Fin rows))
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
       jointBudget D + allowanceOn D (requested D slot R)) :
    Corollary312Variant (concreteVariantData D) :=
  subset312 D _ h

theorem complete_value (slot : ↥D.badChars → Fin 16) :
    allowanceOn D (requested D slot Finset.univ) = residueMean D := by
  rw [full_request,all_positions]
end Selected
end Iut.Joint
end
#print axioms Iut.Joint.subset312
#print axioms Iut.Joint.Selected.masked312
#print axioms Iut.Joint.Selected.complete_value
