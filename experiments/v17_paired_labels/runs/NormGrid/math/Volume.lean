import Shell
noncomputable section
namespace Iut.Scout18
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1300000

/-- New-radius contribution for a base place. The branches are disjoint. -/
def extra (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  if 5 ≤ (p : ℕ) then
    if IsBadK D (sectPlace D.placeSect w) then 1/5
    else
      let v := fiberPlace D.Fmod w
      if v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 then
        if ¬ (3:ℤ) ∣ ordAt v D.jmod then 2/3
        else if ¬ (2:ℤ) ∣ ordAt v (D.jmod - 1728) then 1/2 else 0
      else 0
  else 0

theorem extra_nonneg (p : Nat.Primes) (w : EE.loc D p) : 0 ≤ extra D p w := by
  unfold extra
  dsimp only
  split_ifs <;> norm_num

theorem local_total (p : Nat.Primes) (w : EE.loc D p) :
    (2/5) * (if IsBadK D (sectPlace D.placeSect w) then Real.log p else 0) +
      extra D p w * Real.log p ≤
      LocalConstruct.logShellRadius (sectPlace D.placeSect w) p * Real.log p := by
  have hv := residueChar_sectPlace D.placeSect w
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
  by_cases hb : IsBadK D (sectPlace D.placeSect w)
  · rw [if_pos hb, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hl
    unfold extra
    by_cases hp : 5 ≤ (p:ℕ)
    · rw [if_pos hp, if_pos hb]
      exact le_trans (by norm_num : (2:ℝ)/5 + 1/5 ≤ 3/5) (radius_bad_large D hp _ hv hb)
    · rw [if_neg hp, add_zero]
      exact radius_bad D _ hv hb
  rw [if_neg hb,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_right _ hl
  have hr : 0 ≤ LocalConstruct.logShellRadius (sectPlace D.placeSect w) p :=
    Origin.radius_nonneg hv
  unfold extra
  by_cases hp : 5 ≤ (p:ℕ)
  · rw [if_pos hp,if_neg hb]
    dsimp only
    split_ifs with hi h3 h2
    · exact hr
    · exact (forced_radius D hp _ (residueChar_fiberPlace D.Fmod w) hi).2 h2
    · exact (forced_radius D hp _ (residueChar_fiberPlace D.Fmod w) hi).1 h3
    · exact hr
  · rw [if_neg hp]
    exact hr

def bonusAt : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * (extra D p w * Real.log p)

def twoAt (t : RationalPlace) : ℝ := if t = dyadic then (1/2)*Real.log 2 else 0

theorem bonusAt_nonneg (t : RationalPlace) : 0 ≤ bonusAt D t := by
  rcases t with p | _
  · refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _ _).le ?_
    exact mul_nonneg (extra_nonneg D p w) (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  · exact le_rfl

theorem row_total (t : RationalPlace) :
    (2/5) * massAt D t + twoAt t + bonusAt D t ≤ finiteRow D t := by
  by_cases ht : t = dyadic
  · subst t
    have hz : bonusAt D dyadic = 0 := by
      simp [bonusAt,extra,twoPrime]
    rw [dyadic_zero,hz, twoAt,if_pos rfl,mul_zero,zero_add,add_zero]
    let i : Fin (nC D) := ⟨0,nC_pos D⟩
    have h := packet_two D i
    rw [packet_factor] at h
    change _ ≤ primeMean D twoPrime
    norm_num [i] at h
    linarith only [h]
  rw [twoAt,if_neg ht,add_zero]
  rcases t with p | _
  · rw [massAt,bonusAt,finiteRow,primeMean,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm (2/5),← mul_add]
    exact mul_le_mul_of_nonneg_left (local_total D p w) (weight_pos _ _ _).le
  · simp [massAt,bonusAt,finiteRow]


theorem two_nonneg (t : RationalPlace) : 0 ≤ twoAt t := by
  rw [twoAt]
  split_ifs
  · exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  · exact le_rfl

theorem bonus_support : (Function.support (bonusAt D)).Finite := by
  refine (finiteRow_support D).subset ?_
  intro t ht hz
  have hb : 0 < bonusAt D t := (bonusAt_nonneg D t).lt_of_ne ht.symm
  have ha := row_total D t
  rw [hz] at ha
  linarith only [massAt_nonneg D t, two_nonneg t, ha,hb]

def bonus : ℝ := ∑ᶠ t, bonusAt D t

theorem finite_improved :
    (2/5)*mass D + (1/2)*Real.log 2 + bonus D ≤ finiteMass D := by
  have hd : Function.HasFiniteSupport twoAt := by
    refine (Set.finite_singleton dyadic).subset ?_
    intro t ht
    by_contra h
    exact ht (if_neg h)
  have hs : ∑ᶠ t, twoAt t = (1/2)*Real.log 2 := by
    rw [finsum_eq_single twoAt dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  have hm : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t) :=
    (mass_support D).subset (Function.support_mul_subset_right (fun _ => (2:ℝ)/5) (massAt D))
  have ha : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t + twoAt t) := hm.add hd
  have hb : Function.HasFiniteSupport (bonusAt D) := bonus_support D
  rw [mass,bonus,finiteMass, ← hs,mul_finsum, ← finsum_add_distrib hm hd, ← finsum_add_distrib ha hb]
  exact finsum_le_finsum' (ha.add hb) (finiteRow_support D) (row_total D)

def improved : ℝ := jointBudget D + meanLabels D * bonus D

theorem improved_ge : jointBudget D ≤ improved D := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by unfold meanLabels; positivity) (finsum_nonneg (bonusAt_nonneg D))

theorem improved_le : improved D ≤ logVol D (hullOf D (vcI D)) := by
  refine le_trans ?_ (volume_bounds D).1
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (finite_improved D) (Real.log Real.pi))
    (show 0 ≤ meanLabels D by unfold meanLabels; positivity)
  unfold improved jointBudget
  unfold meanLabels at h ⊢
  linarith only [h]
end Iut.Scout18
end
