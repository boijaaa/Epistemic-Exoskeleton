import CurveShift

noncomputable section
namespace Iut.Limit18
open NumberField Arakelov
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

/-- Signed exterior sum for the singleton support {w}. -/
def outsideOne (x : F) : ℝ :=
    (∑ᶠ v : FinitePlace F, if v = w then 0 else -Real.log (v x)) +
    ∑ v : InfinitePlace F, -(v.mult * Real.log (v x))

theorem product (x : F) (hx : x ≠ 0) : outsideOne w x = Real.log (w x) := by
  let B := ArithLineBundle.principal x hx
  let f := fun v : FinitePlace F => if v = w then B.finDeg v else 0
  have hs : Function.HasFiniteSupport f := by
    refine (Set.finite_singleton w).subset ?_
    intro v hv
    by_contra h
    exact hv (if_neg h)
  have he : ∑ᶠ v, f v = B.finDeg w := by
    rw [finsum_eq_single f w (fun v h => if_neg h)]
    exact if_pos rfl
  have hp : (fun v : FinitePlace F => if v = w then (0:ℝ) else -Real.log (v x)) =
      (fun v => B.finDeg v - f v) := by
    funext v
    simp only [f,B,ArithLineBundle.finDeg_principal]
    split_ifs <;> simp
  have h : (∑ᶠ v, B.finDeg v) + ∑ v : InfinitePlace F, -(v.mult * Real.log (v x)) = 0 :=
    ArithLineBundle.deg_principal x hx
  rw [outsideOne, hp, finsum_sub_distrib B.finite_support_finDeg hs, he,
      show B.finDeg w = _ from ArithLineBundle.finDeg_principal x hx w]
  linarith only [h]

def unitCost : ℝ :=
  ((localDeg F w : ℝ) * Real.log (residueChar w)) / ramIdx F w

theorem cost_pos : 0 < unitCost w := by
  have he : (0 : ℝ) < ramIdx F w := by exact_mod_cast ramIdx_pos' w
  have hl : 0 < Real.log (residueChar w) := Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt)
  have hd : (0 : ℝ) < localDeg F w := by exact_mod_cast LocalConstruct.localDeg_pos w
  unfold unitCost
  positivity

theorem common (E : WeierstrassCurve F) [E.IsElliptic] (hm : HasMultiplicativeReductionAt E w)
    (n : ℕ) : outsideOne w (E.j - n) = (qOrderAt E hm : ℝ) * unitCost w := by
  let t := tateParameterAt E hm
  have ht : t.tateJ = FinitePlace.embedding w.maximalIdeal E.j := tateParameterAt_tateJ E hm
  have h := t.norm_tateJ (twelve_ne_zero w)
  rw [ht,FinitePlace.norm_embedding_eq] at h
  have hn : w (n:F) < w E.j := by
    rw [h,← FinitePlace.norm_embedding_eq,map_natCast]
    exact (IsUltrametricDist.norm_natCast_le_one (localCompletion w) n).trans_lt
      ((one_lt_inv₀ t.norm_q_pos).mpr t.norm_lt_one)
  have hne := sub_ne_zero.mpr (fun he => hn.ne (congrArg (fun y : F => w y) he.symm))
  have heq : w (E.j - n) = w E.j := by
    rw [← FinitePlace.norm_embedding_eq,map_sub,sub_eq_add_neg, ← FinitePlace.norm_embedding_eq]
    have hneg : ‖-FinitePlace.embedding w.maximalIdeal (n:F)‖ <
        ‖FinitePlace.embedding w.maximalIdeal E.j‖ := by
      rw [norm_neg, FinitePlace.norm_embedding_eq,FinitePlace.norm_embedding_eq]
      exact hn
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneg.ne', max_eq_left hneg.le]
  have hov := ordp_tateParameter t (isUniformizer_unifAt w)
  rw [orderNat_eq_qOrderAt E hm ht,ordp] at hov
  have hl : 0 < Real.log (residueChar w) := Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt)
  have hd : (0 : ℝ) < localDeg F w := by exact_mod_cast LocalConstruct.localDeg_pos w
  rw [product w _ hne, heq,h,Real.log_inv,unitCost, (div_eq_iff (mul_pos hd hl).ne').mp hov]
  ring

/-- Every translate has arbitrarily large exterior total even with the
same field, same place, semistability everywhere and the complete
level-five residue pattern. No claim about full initial theta data. -/
theorem unbounded (B : ℝ) :
    ∃ (E : WeierstrassCurve F) (_ : E.IsElliptic) (hm : HasMultiplicativeReductionAt E w),
      (∀ v : FinitePlace F, HasStableReductionAt E v) ∧
      6 ∣ qOrderAt E hm ∧ Nat.Coprime 5 (qOrderAt E hm) ∧
      (∃ k : ℕ, qOrderAt E hm = 6 + 30 * ramIdx F w * k) ∧
      ∀ n : ℕ, B < outsideOne w (E.j - n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B / unitCost w)
  let a := 6 + 30 * ramIdx F w * k
  obtain ⟨E,hE,hs,h⟩ := Realize.simultaneous {w} (Finset.singleton_nonempty w)
    (fun _ => a) (fun _ => by unfold a; omega)
  obtain ⟨hm,he⟩ := h ⟨w,by simp⟩
  change qOrderAt E hm = a at he
  refine ⟨E,hE,hm,hs,?_,?_,⟨k,he⟩,?_⟩
  · rw [he,show a = 6*(1+5*ramIdx F w*k) by unfold a; ring]
    exact dvd_mul_right _ _
  · rw [he,show a = 6+5*(6*ramIdx F w*k) by unfold a; ring,
      Nat.coprime_add_iff_left (dvd_mul_right _ _)]
    decide
  · intro n
    rw [common w E hm,he]
    have ha : k ≤ a := by
      have H := Nat.mul_le_mul_right k (show 1 ≤ 30*ramIdx F w by have := ramIdx_pos' w; omega)
      unfold a
      omega
    exact ((div_lt_iff₀ (cost_pos w)).mp hk).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (cost_pos w).le)
end Iut.Limit18
end
