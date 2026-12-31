import Complete
import Iut.NumberTheory.SixExponentials.LogPrimes

noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17
open scoped Classical
variable (D Y : InitialThetaData.{0})

def below (w : Selected D) : Nat.Primes :=
  ⟨residueChar w.val, residueChar_prime w.val⟩

def coeff (p : Nat.Primes) : ℚ :=
  ∑ w : Selected D with below D w = p,
    (inertDeg D.F w.val : ℚ) / Module.finrank ℚ D.F * order D w

theorem expand (n : ℕ) (S : Finset Nat.Primes) (hS : ∀ w, below D w ∈ S) :
    rest D n = ∑ p ∈ S, coeff D p • Real.log (p.val : ℝ) := by
  rw [rest,conservation,logQ_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := below D) (s := Finset.univ) (t := S)
      (fun i _ => hS i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← (Finset.mem_filter.mp hw).2,Rat.smul_def]
  push_cast
  rfl

/-- Equality of exterior totals cannot hide cancellation across rational
primes, even when the signs of the changes are mixed. -/
theorem by_prime (n m : ℕ) :
    rest D n = rest Y m ↔ ∀ p, coeff D p = coeff Y p := by
  let S := (Finset.univ.image (below D)) ∪ (Finset.univ.image (below Y))
  have hd : ∀ w, below D w ∈ S := fun w => Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hy : ∀ w, below Y w ∈ S := fun w => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  constructor
  · intro h p
    let T := insert p S
    rw [expand D n T (fun w => Finset.mem_insert_of_mem (hd w)),
      expand Y m T (fun w => Finset.mem_insert_of_mem (hy w))] at h
    have hs : ∑ q ∈ T, (coeff D q - coeff Y q) • Real.log (q.val : ℝ) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    exact sub_eq_zero.mp ((linearIndependent_iff'.mp Real.linearIndependent_log_primes)
      T (fun q => coeff D q - coeff Y q) hs p (Finset.mem_insert_self _ _))
  · intro h
    rw [expand D n S hd, expand Y m S hy]
    exact Finset.sum_congr rfl (fun p _ => by rw [h p])

/-- A comparison theorem across two actual inputs. The two inputs need
not have the same field. A positive increase requires exterior room. -/
theorem transfer (m n : ℕ) (h : rest Y m ≤ rest D n)
    (hb : (sFactor (nC Y)-1) * (rest D n / (2 * (Y.ℓ:ℝ))) ≤
      jointBudget Y + residueMean Y) :
    Corollary312Variant (concreteVariantData Y) := by
  apply outside_sufficient Y m
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (by positivity)) (sub_nonneg.mpr Y.one_lt_wallS.le)) hb
end Iut.Scope17
end
#print axioms Iut.Scope17.by_prime
#print axioms Iut.Scope17.transfer
