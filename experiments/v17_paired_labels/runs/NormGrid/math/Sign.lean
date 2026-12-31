import Inter

noncomputable section
namespace Iut.Grid18
open NumberField Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

/-- F has no real embeddings. The argument uses the square root from
   initial theta data, as in LANA, ArcPacketHaar.isComplex_sectInf. -/
theorem no_real (v : InfinitePlace D.F) : ¬ v.IsReal := by
  intro hv
  obtain ⟨r,hr⟩ := D.global.sqrt_neg_one
  have h := congrArg (InfinitePlace.embedding_of_isReal hv) hr
  simp only [map_neg,map_one,map_mul] at h
  nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hv r)]

open InfinitePlace in
theorem signed_norm (x : D.F) :
    (Algebra.norm ℚ x : ℝ) = ∏ v : InfinitePlace D.F, (v x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, Complex.ofReal_prod]
  have H := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [show (algebraMap ℚ ℂ) (Algebra.norm ℚ x) = ((Algebra.norm ℚ x : ℚ):ℂ) by simp] at H
  rw [H]
  rw [← Fintype.prod_equiv RingHom.equivRatAlgHom (fun f => f x)
      (fun φ => φ x) fun _ => by simp [RingHom.equivRatAlgHom_apply],
      ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => φ x)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have he : (Finset.univ.filter (fun φ => InfinitePlace.mk φ = w)) =
      {embedding w, ComplexEmbedding.conjugate (embedding w)} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    conv_lhs => rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate, star_involutive.eq_iff]
  have hn : embedding w ≠ ComplexEmbedding.conjugate (embedding w) := by
    rw [Ne,eq_comm, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
    exact no_real D w
  rw [he,Finset.prod_pair hn, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, InfinitePlace.norm_embedding_eq]

theorem positive (n : ℕ) : 0 < normValue D n := by
  refine lt_of_le_of_ne ?_ (normValue_ne D n).symm
  rw [normValue, signed_norm D]
  exact Finset.prod_nonneg fun v _ => sq_nonneg _

theorem exact_score (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    Real.exp ((dimF D:ℝ)*D.qPilot.logQ) =
      ∑ i ∈ T, Real.exp (finitePart D i) / divisor T i := by
  conv_lhs => rw [← mul_one (Real.exp _), interpolation D T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sample, abs_of_pos (positive D i), mul_div_assoc]

/-- Nonnegative measurements suffice on the positive-weight nodes only. -/
def upperGrid (T : Finset ℕ) := T.filter fun i => 0 < divisor T i
def halfScore (T : Finset ℕ) (U : ℕ → ℝ) := ∑ i ∈ upperGrid T, Real.exp (U i) / divisor T i

theorem reduced (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (U : ℕ → ℝ) (hU : ∀ i ∈ upperGrid T, finitePart D i ≤ U i) :
    Real.exp ((dimF D:ℝ)*D.qPilot.logQ) ≤ halfScore T U := by
  rw [exact_score D T hT, halfScore, upperGrid, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (hU i (Finset.mem_filter.mpr ⟨hi,h⟩))) h.le
  · exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.mp h)

theorem reduced_le_score (T : Finset ℕ) (U : ℕ → ℝ) : halfScore T U ≤ score T U := by
  rw [halfScore,upperGrid, Finset.sum_filter,score]
  refine Finset.sum_le_sum fun i hi => ?_
  split_ifs with h
  · rw [abs_of_pos h]
  · positivity

end Iut.Grid18
end
