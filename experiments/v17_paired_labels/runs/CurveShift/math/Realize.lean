import ThetaJoint
import Iut.Tripod.StableOdd
import Iut.Tripod.TwoAdic

/- The proof of tate_order adapts LANA Project, Iut/Tripod/TwoAdic.lean
   (2026, Apache-2.0) to arbitrary multiplicative places. -/
noncomputable section
namespace Iut.Realize
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WeierstrassCurve WithZero
open scoped WithZero
variable {F : Type} [Field F] [NumberField F]

theorem tate_order (E : WeierstrassCurve F) [E.IsElliptic] (w : FinitePlace F)
    (hm : HasMultiplicativeReductionAt E w) :
    w.maximalIdeal.valuation F E.j = exp ((qOrderAt E hm : ℕ) : ℤ) := by
  let t := tateParameterAt E hm
  have hq : Valued.v (t.q : localCompletion w) = exp (-((qOrderAt E hm : ℕ) : ℤ)) :=
    valued_tateParameter_q _ (isUniformizer_unifAt w)
  have hJ : t.tateJ = FinitePlace.embedding w.maximalIdeal E.j := tateParameterAt_tateJ E hm
  have h1 : ‖t.tateJ * (t.q : localCompletion w)‖ = 1 := by
    rw [norm_mul, t.norm_tateJ (twelve_ne_zero w),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr t.q.ne_zero)]
  rw [norm_eq_one_iff_valued, map_mul, hJ, hq, FinitePlace.embedding_apply,
    valuedAdicCompletion_eq_valuation', exp_neg] at h1
  rw [eq_inv_of_mul_eq_one_left h1, inv_inv]

/-- Congruence modulo one additional power fixes the valuation exactly. -/
theorem prescribe (S : Finset (FinitePlace F)) (a : ↥S → ℕ) :
    ∃ t : 𝓞 F, ∀ w : ↥S, w.val.maximalIdeal.intValuation t =
      exp (-(a w : ℤ)) := by
  classical
  let P (w : ↥S) := w.val.maximalIdeal
  let I (w : ↥S) := (P w).asIdeal ^ (a w+1)
  have cop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    change IsCoprime ((P i).asIdeal ^ (a i+1)) ((P j).asIdeal ^ (a j+1))
    apply IsCoprime.pow
    haveI := (P i).isMaximal
    haveI := (P j).isMaximal
    apply Ideal.isCoprime_of_isMaximal
    intro h
    exact hij (Subtype.ext (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)))
  choose π hπ using fun i : ↥S => (P i).intValuation_exists_uniformizer
  obtain ⟨t,ht⟩ := Ideal.exists_forall_sub_mem_ideal cop (fun i => (π i)^(a i))
  refine ⟨t, fun i => ?_⟩
  have eq : (P i).intValuation ((π i)^(a i)) = exp (-(a i : ℤ)) := by
    rw [map_pow, hπ i, ← exp_nsmul]
    simp
  have hl := ((P i).intValuation_le_pow_iff_mem _ (a i+1)).mpr (ht i)
  refine Eq.trans ((P i).intValuation.map_eq_of_sub_lt (lt_of_le_of_lt hl ?_)) eq
  rw [eq, exp_lt_exp]
  omega

def family (t : F) : WeierstrassCurve F := ⟨1,0,0,0,t⟩

omit [NumberField F] in
theorem unit_c4 (t : F) : (family t).c₄ = 1 := by
  norm_num [family, c₄, b₂, b₄]

omit [NumberField F] in
theorem disc (t : F) : (family t).Δ = -t * (1+432*t) := by
  simp [family, Δ, b₂, b₄, b₆, b₈]
  ring

theorem integral (t : 𝓞 F) (v : FinitePlace F) :
    IsIntegralModel (v.maximalIdeal.valuation F) (family (algebraMap (𝓞 F) F t)) := by
  refine ⟨by simp [family],by simp [family],by simp [family],by simp [family],?_⟩
  exact v.maximalIdeal.valuation_le_one (K := F) t

theorem stable (t : 𝓞 F) (v : FinitePlace F) :
    HasStableReductionAt (family (algebraMap (𝓞 F) F t)) v := by
  apply hasStableReductionAt_of_isStableModel _ v 1
  rw [one_smul]
  have hi := integral t v
  rcases (hi.Δ).eq_or_lt with he|hl
  · exact Or.inl ⟨hi,he⟩
  · exact Or.inr ⟨hi,hl,by rw [unit_c4,map_one]⟩

theorem order_disc (v : FinitePlace F) (t : F) (n : ℕ) (hn : 0 < n)
    (ht : v.maximalIdeal.valuation F t = exp (-(n:ℤ))) :
    v.maximalIdeal.valuation F (family t).Δ = exp (-(n:ℤ)) := by
  let W := v.maximalIdeal.valuation F
  have ht1 : W t < 1 := by
    change v.maximalIdeal.valuation F t < 1
    rw [ht, ← exp_zero, exp_lt_exp]
    omega
  have h432 : W (432:F) ≤ 1 := by
    simpa only [map_ofNat] using v.maximalIdeal.valuation_le_one (K := F) (432 : 𝓞 F)
  have hh : W (432*t) < W 1 := by
    rw [map_one,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h432) ht1
  rw [disc, map_mul, Valuation.map_neg, ht, W.map_add_eq_of_lt_left hh, map_one, mul_one]

theorem order_curve (v : FinitePlace F) (t : 𝓞 F) (n : ℕ) (hn : 0 < n)
    (ht : v.maximalIdeal.intValuation t = exp (-(n:ℤ)))
    [he : (family (algebraMap (𝓞 F) F t)).IsElliptic] :
    ∃ hm : HasMultiplicativeReductionAt (family (algebraMap (𝓞 F) F t)) v,
      qOrderAt _ hm = n := by
  have hd := order_disc v (algebraMap (𝓞 F) F t) n hn (by rw [valuation_of_algebraMap, ht])
  have hΔ : v.maximalIdeal.valuation F (family (algebraMap (𝓞 F) F t)).Δ < 1 := by
    rw [hd, ← exp_zero, exp_lt_exp]
    omega
  have hm : HasMultiplicativeReductionAt (family (algebraMap (𝓞 F) F t)) v := by
    refine ⟨1,?_⟩
    rw [one_smul]
    exact hasMultiplicativeReduction_baseChange_of_isMultModel _ _
      ⟨integral t v,hΔ,by rw [unit_c4, map_one]⟩
  refine ⟨hm,?_⟩
  have h := tate_order _ v hm
  rw [WeierstrassCurve.j, unit_c4, one_pow, mul_one,
    Units.val_inv_eq_inv_val, coe_Δ', map_inv₀, hd, exp_neg, inv_inv] at h
  exact_mod_cast (exp_injective h.symm)

/-- Over any number field, one semistable elliptic curve realizes arbitrary
positive Tate orders on a prescribed nonempty finite set of finite places.
Additional bad places are permitted. -/
theorem simultaneous (S : Finset (FinitePlace F)) (hne : S.Nonempty)
    (a : ↥S → ℕ) (ha : ∀ w, 0 < a w) :
    ∃ (E : WeierstrassCurve F) (_ : E.IsElliptic),
      (∀ v : FinitePlace F, HasStableReductionAt E v) ∧
      ∀ w : ↥S, ∃ h : HasMultiplicativeReductionAt E w.val, qOrderAt E h = a w := by
  classical
  obtain ⟨t,ht⟩ := prescribe S a
  obtain ⟨w,hw⟩ := hne
  have hd := order_disc w (algebraMap (𝓞 F) F t) _ (ha ⟨w,hw⟩)
    (by rw [valuation_of_algebraMap]; exact ht ⟨w,hw⟩)
  haveI hE : (family (algebraMap (𝓞 F) F t)).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]
    intro h
    rw [h,map_zero] at hd
    exact WithZero.exp_ne_zero hd.symm
  exact ⟨_, hE, stable t, fun v => order_curve v.val t (a v) (ha v) (ht v)⟩

end Iut.Realize
end
#print axioms Iut.Realize.simultaneous
