import Iut.Cor312.ThetaData.Basic
import Iut.Cor312.ThetaData.PlaceUnder
import Iut.Cor312.ThetaData.ValuationTransfer
import Mathlib.Data.Nat.Prime.Int

namespace Iut.Scout18

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve

variable {F : Type*} [Field F] [NumberField F]

/-- The sign convention is positive at a zero. The totalized value at zero is zero. -/
noncomputable def ordAt (w : FinitePlace F) (x : F) : ℤ :=
  -WithZero.log (w.maximalIdeal.valuation F x)

omit [NumberField F] in
lemma j_sub_1728 (E : WeierstrassCurve F) [E.IsElliptic] :
    E.j - 1728 = E.Δ⁻¹ * E.c₆ ^ 2 := by
  have hΔ : E.Δ ≠ 0 := by rw [← coe_Δ']; exact E.Δ'.ne_zero
  rw [j_eq_inv_Δ_mul, eq_comm, eq_sub_iff_add_eq]
  calc
    _ = E.Δ⁻¹ * (E.c₆ ^ 2 + 1728 * E.Δ) := by
      rw [mul_add, mul_left_comm E.Δ⁻¹ (1728 : F), inv_mul_cancel₀ hΔ, mul_one]
    _ = _ := by rw [E.c_relation, add_comm (E.c₆ ^ 2), sub_add_cancel]

lemma divisibilities_at_integral_j (E : WeierstrassCurve F) [E.IsElliptic]
    (w : FinitePlace F) (hst : HasStableReductionAt E w)
    (hint : w.maximalIdeal.valuation F E.j ≤ 1) :
    (3 : ℤ) ∣ ordAt w E.j ∧ (2 : ℤ) ∣ ordAt w (E.j - 1728) := by
  have hg : HasGoodReductionAt E w :=
    hst.resolve_right (fun hm => (not_lt.mpr hint) (one_lt_valuation_j_of_mult E w hm))
  obtain ⟨C, hC⟩ := hg
  haveI : ((C • E).baseChange (w.maximalIdeal.adicCompletion F)).HasGoodReduction
    (w.maximalIdeal.adicCompletionIntegers F) := hC
  have hΔ : ‖((C • E).baseChange (w.maximalIdeal.adicCompletion F)).Δ‖ = 1 :=
    (valuation_eq_one_iff w _).1 HasGoodReduction.goodReduction
  rw [baseChange_adicCompletion_eq, map_Δ, norm_emb_eq_one_iff] at hΔ
  rw [← variableChange_j E C]
  constructor
  · refine ⟨ordAt w (C • E).c₄, ?_⟩
    unfold ordAt
    rw [j_eq_inv_Δ_mul, map_mul, map_inv₀, hΔ, inv_one, one_mul, map_pow,
      WithZero.log_pow, nsmul_eq_mul, mul_neg]
    norm_num
  · refine ⟨ordAt w (C • E).c₆, ?_⟩
    unfold ordAt
    rw [j_sub_1728, map_mul, map_inv₀, hΔ, inv_one, one_mul, map_pow,
      WithZero.log_pow, nsmul_eq_mul, mul_neg]
    norm_num

theorem theta_divisibilities (D : InitialThetaData) (w : FinitePlace D.F)
    (hint : w.maximalIdeal.valuation D.F D.E.j ≤ 1) :
    (3 : ℤ) ∣ ordAt w D.E.j ∧ (2 : ℤ) ∣ ordAt w (D.E.j - 1728) :=
  divisibilities_at_integral_j D.E w (D.global.stable_reduction w) hint

variable {k : Type*} [Field k] [NumberField k] [Algebra k F]
  {w : FinitePlace F} {v : FinitePlace k}

lemma ordAt_ext (hwv : FinitePlace.LiesOver w v) (x : k) :
    ordAt w (algebraMap k F x) =
      (v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal : ℤ) * ordAt v x := by
  unfold ordAt
  rw [valuation_algebraMap_eq_pow hwv, WithZero.log_pow, nsmul_eq_mul, mul_neg]

/-- A failure of either divisibility downstairs forces ramification upstairs. -/
theorem forced_ramification (E : WeierstrassCurve F) [E.IsElliptic]
    (hwv : FinitePlace.LiesOver w v) (hst : HasStableReductionAt E w)
    (x : k) (hx : algebraMap k F x = E.j) (hint : v.maximalIdeal.valuation k x ≤ 1) :
    (¬ (3 : ℤ) ∣ ordAt v x → 3 ∣ v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal) ∧
    (¬ (2 : ℤ) ∣ ordAt v (x - 1728) →
      2 ∣ v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal) := by
  have hi := (valuation_algebraMap_le_one_iff hwv x).mpr hint
  rw [hx] at hi
  obtain ⟨h3, h2⟩ := divisibilities_at_integral_j E w hst hi
  rw [← hx, ordAt_ext hwv] at h3
  rw [← hx, ← map_ofNat (algebraMap k F) 1728, ← map_sub, ordAt_ext hwv] at h2
  constructor
  · intro h
    exact_mod_cast (Int.prime_three.dvd_mul.mp h3).resolve_right h
  · intro h
    exact_mod_cast (Int.prime_two.dvd_mul.mp h2).resolve_right h

end Iut.Scout18
