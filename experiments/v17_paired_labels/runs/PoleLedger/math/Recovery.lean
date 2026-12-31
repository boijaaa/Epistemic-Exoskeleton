import Grid
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def selectedProduct : ℕ :=
  ∏ w : Selected D, residueChar w.val ^ (inertDeg D.F w.val * order D w)
def base : ℕ := ∏ w : Selected D, residueChar w.val
def exponent (w : FinitePlace D.F) : ℕ :=
  if h : HasMultiplicativeReductionAt D.E w then inertDeg D.F w * qOrderAt D.E h else 0
def factorAt (w : FinitePlace D.F) := residueChar w ^ exponent D w
def extProduct := ∏ w ∈ poles D, factorAt D w
def overlap (w : FinitePlace D.F) := residueChar w ∣ base D
def shared := ∏ w ∈ poles D with overlap D w, factorAt D w
def separate := ∏ w ∈ poles D with ¬overlap D w, factorAt D w

theorem selected_cast : mainValue D = (selectedProduct D : ℝ) := by
  rw [mainValue, logQ_sum, Finset.mul_sum, Real.exp_sum, selectedProduct, Nat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hp : (0:ℝ) < residueChar w.val := by exact_mod_cast (residueChar_prime w.val).pos
  have hd := dim_pos D
  rw [Nat.cast_pow, ← Real.exp_log hp, ← Real.exp_nat_mul, Real.exp_log hp]
  congr 1
  change (dimF D:ℝ) * ((inertDeg D.F w.val:ℝ) / dimF D * _ * _) = _
  push_cast
  field_simp

theorem factorAt_cast (w : FinitePlace D.F) (hw : w ∈ poles D) :
    Real.exp (pole D w) = (factorAt D w : ℝ) := by
  have hn : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
  obtain ⟨hs,hp⟩ := (pole_iff D w).mp (lt_of_le_of_ne (pole_nonneg D w) hn.symm)
  have hm : HasMultiplicativeReductionAt D.E w := by
    apply (hasMultiplicativeReductionAt_iff_of_stable D.E w (D.global.stable_reduction w)).mpr
    rw [← norm_emb_le_one_iff, FinitePlace.norm_embedding_eq]
    exact not_le.mpr hp
  have he := Limit18.common w D.E hm 0
  rw [Limit18.product w _ (translated_ne_zero D 0), Nat.cast_zero, sub_zero] at he
  have hq : (0:ℝ) < residueChar w := by exact_mod_cast (residueChar_prime w).pos
  have hr : (0:ℝ) < ramIdx D.F w := by exact_mod_cast LocalConstruct.ramIdx_pos w
  rw [pole, if_neg hs, max_eq_left (Real.log_pos hp).le, he, factorAt, exponent, dif_pos hm,
    Nat.cast_pow, ← Real.exp_log hq, ← Real.exp_nat_mul]
  congr 1
  rw [Limit18.unitCost,localDeg]
  push_cast
  field_simp

theorem ext_cast : Real.exp (loss D) = (extProduct D : ℝ) := by
  have h : Function.support (pole D) ⊆ ↑(poles D) := fun _ h => (Set.Finite.mem_toFinset _).mpr h
  rw [loss, finsum_eq_sum_of_support_subset _ h, Real.exp_sum, extProduct, Nat.cast_prod]
  exact Finset.prod_congr rfl (factorAt_cast D)

theorem ext_split : shared D * separate D = extProduct D :=
  Finset.prod_filter_mul_prod_filter_not (poles D) (overlap D) (factorAt D)

theorem whole_integer (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    whole D T = ((selectedProduct D * shared D * separate D : ℕ) : ℝ) := by
  rw [exact_raw D T hT, selected_cast, ext_cast, mul_assoc, ext_split, Nat.cast_mul, mul_comm]

/-- Select the part of N supported at rational primes dividing B. -/
def extract (N B : ℕ) := Nat.gcd N (B ^ N)

theorem extract_lemma {B y m : ℕ} (hB : 0 < B) (h : 0 < y * m)
    (hy : ∀ p : ℕ, Nat.Prime p → p ∣ y → p ∣ B) (hm : m.Coprime B) :
    extract (y*m) B = y := by
  have yy := (Nat.pos_of_mul_pos_right h)
  have hp : y ∣ B ^ (y*m) := by
    apply (Nat.factorization_le_iff_dvd yy.ne' (pow_ne_zero _ hB.ne')).mp
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hz : y.factorization p = 0
    · exact hz.le.trans (Nat.zero_le _)
    have ha := not_or.mp (mt (Nat.factorization_eq_zero_iff y p).mpr hz)
    have pp := not_not.mp ha.1
    have hd := not_not.mp (not_or.mp ha.2).1
    exact (Nat.factorization_lt p yy.ne').le.trans ((Nat.le_of_dvd h (dvd_mul_right _ _)).trans
      (Nat.le_mul_of_pos_right _ (pp.factorization_pos_of_dvd hB.ne' (hy p pp hd))))
  apply Nat.dvd_antisymm
  · exact ((hm.pow_right (y*m)).of_dvd_right (Nat.gcd_dvd_right _ _)).symm.dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_gcd (dvd_mul_right _ _) hp

theorem shared_support (p : ℕ) (hp : p.Prime) (h : p ∣ selectedProduct D * shared D) :
    p ∣ base D := by
  rcases hp.dvd_mul.mp h with h|h
  · obtain ⟨w,hw,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (hp.dvd_of_dvd_pow hd).trans (Finset.dvd_prod_of_mem _ hw)
  · obtain ⟨w,hw,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (hp.dvd_of_dvd_pow hd).trans (Finset.mem_filter.mp hw).2

theorem separate_coprime : (separate D).Coprime (base D) := by
  refine Nat.coprime_prod_left_iff.mpr fun w hw => ?_
  exact ((residueChar_prime w).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hw).2).pow_left _

theorem selected_pos : 0 < selectedProduct D := by
  exact Finset.prod_pos fun w _ => pow_pos (residueChar_prime w.val).pos _

theorem overlap_pos : 0 < shared D := by
  exact Finset.prod_pos fun w _ => pow_pos (residueChar_prime w).pos _

theorem recovery (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    extract N (base D) = selectedProduct D * shared D := by
  have he : N = selectedProduct D * shared D * separate D := by
    exact_mod_cast hn.symm.trans (whole_integer D T hT)
  rw [he]
  have hb : 0 < base D := Finset.prod_pos fun w _ => (residueChar_prime w.val).pos
  have hm : 0 < separate D := Finset.prod_pos fun w _ => pow_pos (residueChar_prime w).pos _
  exact extract_lemma hb (Nat.mul_pos (Nat.mul_pos (selected_pos D) (overlap_pos D)) hm)
    (shared_support D) (separate_coprime D)

theorem restore (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    Real.exp (loss D) = ((N / extract N (base D) * shared D : ℕ) : ℝ) := by
  have he : N = selectedProduct D * shared D * separate D := by
    exact_mod_cast hn.symm.trans (whole_integer D T hT)
  rw [recovery D T hT N hn, he, Nat.mul_div_cancel_left _ (Nat.mul_pos (selected_pos D) (overlap_pos D)),
    ext_cast, mul_comm, ext_split]

theorem without_overlap (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N)
    (hs : ∀ w ∈ poles D, ¬overlap D w) :
    extract N (base D) = selectedProduct D ∧ Real.exp (loss D) = ((N / extract N (base D) : ℕ) : ℝ) := by
  have h : shared D = 1 := by
    rw [shared, Finset.filter_eq_empty_iff.mpr hs, Finset.prod_empty]
  exact ⟨by simpa [h] using recovery D T hT N hn, by simpa [h] using restore D T hT N hn⟩
end Iut.Pole19
end
