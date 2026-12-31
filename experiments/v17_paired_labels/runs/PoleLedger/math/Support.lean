import Bridge
import Recovery
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

theorem at_overlap (w : FinitePlace D.F) :
    overlap D w ↔ ∃ u : Selected D, residueChar w = residueChar u.val := by
  rw [overlap,base,(residueChar_prime w).prime.dvd_finsetProd_iff]
  simp only [Finset.mem_univ,true_and]
  exact exists_congr fun u => Nat.prime_dvd_prime_iff_eq (residueChar_prime w) (residueChar_prime u.val)

theorem odd_overlap (w : FinitePlace D.F) (hs : overlap D w) : residueChar w ≠ 2 := by
  obtain ⟨u,hu⟩ := (at_overlap D w).mp hs
  obtain ⟨a,ha,hua⟩ := D.qPilot.mem_bad u.property
  rw [hu, residueChar_eq_of_liesOver hua]
  obtain ⟨k,hk⟩ := D.global.bad_odd a ha
  omega

def minOrder (w : FinitePlace D.F) : ℕ := if residueChar w = 2 then 1 else 6
def minFactor (w : FinitePlace D.F) := residueChar w ^ (inertDeg D.F w * minOrder D w)
def supportProduct (S : Finset (FinitePlace D.F)) := ∏ w ∈ S, minFactor D w
def sharedMin := supportProduct D ((poles D).filter (overlap D))

theorem order_constraint (w : FinitePlace D.F) (hw : w ∈ poles D) :
    inertDeg D.F w * minOrder D w ∣ exponent D w := by
  have hn : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
  have ht := ((pole_iff D w).mp (lt_of_le_of_ne (pole_nonneg D w) hn.symm)).2
  let a := placeUnder (k := D.Fmod) w
  have hu : FinitePlace.LiesOver w a := liesOver_placeUnder w
  have va : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 := by
    intro he
    have hz : w.maximalIdeal.valuation D.F D.E.j ≤ 1 :=
      (valuation_algebraMap_le_one_iff hu D.jmod).mpr he
    rw [← norm_emb_le_one_iff, FinitePlace.norm_embedding_eq] at hz
    exact ht.not_ge hz
  rw [exponent, dif_pos (Bridge19.mult D va w hu)]
  apply Nat.mul_dvd_mul_left
  rw [minOrder]
  split_ifs with h
  · exact one_dvd _
  · exact Bridge19.six D (by rwa [← residueChar_eq_of_liesOver hu]) va w hu

theorem factor_large (w : FinitePlace D.F) (hw : w ∈ poles D) :
    1 < factorAt D w := by
  have hn : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
  have hp := Real.one_lt_exp_iff.mpr (lt_of_le_of_ne (pole_nonneg D w) hn.symm)
  rw [factorAt_cast D w hw] at hp
  exact_mod_cast hp

theorem minFactor_dvd (w : FinitePlace D.F) (hw : w ∈ poles D) :
    minFactor D w ∣ factorAt D w := by
  have hp : 0 < exponent D w := by
    by_contra! hz
    have h := factor_large D w hw
    rw [factorAt, Nat.eq_zero_of_le_zero hz, pow_zero] at h
    exact lt_irrefl _ h
  exact pow_dvd_pow _ (Nat.le_of_dvd hp (order_constraint D w hw))

theorem support_dvd (S : Finset (FinitePlace D.F)) (hs : S ⊆ poles D) :
    supportProduct D S ∣ extProduct D := by
  have hd : supportProduct D S ∣ ∏ w ∈ S, factorAt D w :=
    Finset.prod_dvd_prod_of_dvd _ _ fun w hw => minFactor_dvd D w (hs hw)
  exact hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hs)

theorem min_shared_dvd : sharedMin D ∣ shared D :=
  Finset.prod_dvd_prod_of_dvd _ _ fun w hw => minFactor_dvd D w (Finset.mem_filter.mp hw).1

theorem shared_formula : sharedMin D =
    ∏ w ∈ poles D with overlap D w, residueChar w ^ (inertDeg D.F w * 6) := by
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [minFactor, minOrder, if_neg (odd_overlap D w (Finset.mem_filter.mp hw).2)]

theorem shared_one : shared D = 1 ↔ ∀ w ∈ poles D, ¬overlap D w := by
  constructor
  · intro h w hw hs
    have hd : factorAt D w ∣ shared D := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hw,hs⟩)
    rw [h] at hd
    exact (factor_large D w hw).not_ge (Nat.le_of_dvd (by decide) hd)
  · intro h
    rw [shared,Finset.filter_eq_empty_iff.mpr h, Finset.prod_empty]

theorem recovery_iff (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    extract N (base D) = selectedProduct D ↔ ∀ w ∈ poles D, ¬overlap D w := by
  rw [recovery D T hT N hn, ← shared_one]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left (selected_pos D) (h.trans (mul_one _).symm),
    fun h => by rw [h,mul_one]⟩

theorem shared_upper (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    selectedProduct D * sharedMin D ≤ extract N (base D) := by
  rw [recovery D T hT N hn]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (overlap_pos D) (min_shared_dvd D))
end Iut.Pole19
end
