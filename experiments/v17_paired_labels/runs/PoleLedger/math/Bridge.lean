import NormGrid

/- Adapts the Tate torsion argument in NormGrid and LANA Iut.Anabelian.LocalInputs
   (LANA Project, 2026, Apache-2.0). VBad itself is left unchanged. -/
noncomputable section
namespace Iut.Bridge19
open NumberField WeierstrassCurve Anabelian WithZero Scout18
open scoped Valued Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1800000

/-- No assumption on the chosen bad set is needed to lift a pole to a multiplicative place. -/
theorem mult {a : FinitePlace D.Fmod} (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (w : FinitePlace D.F) (hw : FinitePlace.LiesOver w a) :
    HasMultiplicativeReductionAt D.E w :=
  (hasMultiplicativeReductionAt_iff_of_stable D.E w (D.global.stable_reduction w)).mpr
    (fun h => ha ((valuation_algebraMap_le_one_iff hw D.jmod).mp h))

private lemma local_root {K : Type} [Field K] [NumberField K] [Algebra D.F K]
    {v : FinitePlace K} {w : FinitePlace D.F} (h : FinitePlace.LiesOver v w)
    (hm : HasMultiplicativeReductionAt D.E w) {n : ℕ} (hn : n ≠ 0) (x : localCompletion v)
    (hx : x ^ n = embedCompletion h ((tateParameterAt D.E hm).q : localCompletion w)) :
    n ∣ relRamIdx v w * qOrderAt D.E hm := by
  have hy : embedCompletion h ((tateParameterAt D.E hm).q : localCompletion w) ≠ 0 :=
    (map_ne_zero _).mpr (Units.ne_zero _)
  have hv := congrArg (fun z : localCompletion v => Valued.v z) hx
  have hz : Valued.v x ≠ 0 := by
    apply (Valuation.ne_zero_iff _).mpr
    intro h0
    rw [h0, zero_pow hn] at hx
    exact hy hx.symm
  rw [map_pow, ← exp_log hz, valued_embedCompletion, valued_tateParameter_q _
    (isUniformizer_unifAt w), ← exp_nsmul, ← exp_nsmul, exp_inj,
    nsmul_eq_mul, nsmul_eq_mul] at hv
  have hd : (n : ℤ) ∣ (relRamIdx v w : ℤ) * qOrderAt D.E hm := by
    unfold qOrderAt
    refine ⟨-log (Valued.v x), ?_⟩
    linear_combination hv
  exact_mod_cast hd


/-- At every pole of odd residue characteristic, including those outside VBad,
    the actual Tate order in F is a positive multiple of six. -/
theorem six {a : FinitePlace D.Fmod} (hp : residueChar a ≠ 2)
    (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (w : FinitePlace D.F) (hw : FinitePlace.LiesOver w a) :
    6 ∣ qOrderAt D.E (mult D ha w hw) := by
  let K : IntermediateField D.F D.Fbar := ⊥
  letI : DecidableEq ↥K := fun x y => Classical.propDecidable (x = y)
  letI : FiniteDimensional D.F ↥K :=
    (IntermediateField.botEquiv D.F D.Fbar).symm.toLinearEquiv.finiteDimensional
  letI : NumberField ↥K := NumberField.of_module_finite D.F ↥K
  obtain ⟨v, hv⟩ := FinitePlace.exists_liesOver (K := ↥K) w
  have he : relRamIdx v w = 1 := by
    have hle := relRamIdx_le_finrank hv
    have hfin : Module.finrank D.F ↥K = 1 := IntermediateField.finrank_bot
    have hne := relRamIdx_ne_zero hv
    omega
  let T := AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ)
  let f : D.E.toAffine.Point →+ (curveK D.E K).toAffine.Point := pointMap D.E (algebraMap D.F ↥K)
  let TK : AddSubgroup (curveK D.E K).toAffine.Point := T.map f
  have ht : TK ≤ AddSubgroup.torsionBy (curveK D.E K).toAffine.Point ((3 : ℕ) : ℤ) := by
    rintro _ ⟨P,hP,rfl⟩
    change P ∈ AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ) at hP
    rw [AddSubgroup.torsionBy.nsmul_iff] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hc : 3 * 3 ≤ Nat.card ↥TK := by
    have hc' : Nat.card ↥T = Nat.card ↥TK :=
      Nat.card_congr (T.equivMapOfInjective f (pointMap_injective D.E (algebraMap D.F ↥K))).toEquiv
    rw [← hc']
    exact nine_le_card_torsionBy_three17 D.E D.global.six_torsion_rational

  have hodd : ∀ z ∈ ({a} : Set (FinitePlace D.Fmod)), residueChar z ≠ 2 := by
    rintro _ rfl
    exact hp
  have hmult : ∀ z ∈ ({a} : Set (FinitePlace D.Fmod)), ∀ y : FinitePlace D.F,
      FinitePlace.LiesOver y z → HasMultiplicativeReductionAt D.E y := by
    rintro _ rfl
    exact mult D ha
  have hb := isBadPlace_of_liesOver D.E K hv
    (show w ∈ badPlacesOver D.F D.E {a} from ⟨a,rfl,hw⟩)
  let S := tateStructureOfTorsion D.E K 3 hodd hmult
    Nat.prime_three (by decide) TK ht hc hb
  have h3 : 3 * 3 ≤ Nat.card ↥(TateStructure.torsion 3 (curveKw D.E K v)) := by
    haveI := S.finite_torsion 3
    let g : (curveK D.E K).toAffine.Point →+ (curveKw D.E K v).toAffine.Point := pointMap (curveK D.E K) (emb K v)
    have hg : ∀ P ∈ TK, g P ∈ TateStructure.torsion 3 (curveKw D.E K v) := by
      intro P hP
      have hP' := ht hP
      rw [AddSubgroup.torsionBy.nsmul_iff] at hP' ⊢
      rw [← map_nsmul, hP', map_zero]
    refine hc.trans (Nat.card_le_card_of_injective (fun P => ⟨g P.1, hg P.1 P.2⟩) ?_)
    intro P Q hpq
    exact Subtype.ext (pointMap_injective (curveK D.E K) (emb K v) (congrArg Subtype.val hpq))
  obtain ⟨x, hx⟩ := S.exists_pow_eq_q 3 (by decide) h3
    (four_le_card_torsion_two D.E K D.twoTorsionRational v S)

  let hm := mult D ha w hw
  rw [TateStructure.t_q_eq_embedCompletion hv S (tateParameterAt D.E hm)
    (tateParameterAt_tateJ D.E hm)] at hx
  have hd := local_root D hv hm (n := 2 * 3) (by decide) x hx
  rw [he, one_mul] at hd
  exact hd

/-- The full ℓ-torsion field is used here without assuming the pole order prime to ℓ. -/
theorem ell {a : FinitePlace D.Fmod} (hp : residueChar a ≠ 2)
    (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (w : FinitePlace D.F) (hw : FinitePlace.LiesOver w a)
    (z : FinitePlace D.Kt) (hz : FinitePlace.LiesOver z w) :
    D.ℓ ∣ relRamIdx z w * qOrderAt D.E (mult D ha w hw) := by
  have hodd : ∀ u ∈ ({a} : Set (FinitePlace D.Fmod)), residueChar u ≠ 2 := by
    rintro _ rfl
    exact hp
  have hmult : ∀ u ∈ ({a} : Set (FinitePlace D.Fmod)), ∀ y : FinitePlace D.F,
      FinitePlace.LiesOver y u → HasMultiplicativeReductionAt D.E y := by
    rintro _ rfl
    exact mult D ha
  have hb := isBadPlace_of_liesOver D.E D.prime.torsionField hz
    (show w ∈ badPlacesOver D.F D.E {a} from ⟨a,rfl,hw⟩)
  have hne : D.prime.ℓ ≠ 2 := by have := D.prime.five_le; omega
  let S := tateStructureOfTorsion D.E D.prime.torsionField D.prime.ℓ hodd hmult
    D.prime.ℓ_prime hne D.prime.TK le_rfl
    ((sq D.prime.ℓ).symm.le.trans D.prime.card_TK.symm.le) hb
  letI : NeZero D.prime.ℓ := ⟨D.prime.ℓ_prime.ne_zero⟩
  have hc : D.prime.ℓ * D.prime.ℓ ≤
      Nat.card ↥(TateStructure.torsion D.prime.ℓ (curveKw D.E D.prime.torsionField z)) := by
    haveI := S.finite_torsion D.prime.ℓ
    rw [← TateFamily.card_imageTK D.prime (w := z)]
    exact AddSubgroup.card_le_of_le (TateFamily.imageTK_le_torsion D.prime)
  obtain ⟨x, hx⟩ := S.exists_pow_eq_q D.prime.ℓ (D.prime.ℓ_prime.odd_of_ne_two hne) hc
    (four_le_card_torsion_two D.E D.prime.torsionField D.twoTorsionRational z S)
  let hm := mult D ha w hw
  rw [TateStructure.t_q_eq_embedCompletion hz S (tateParameterAt D.E hm)
    (tateParameterAt_tateJ D.E hm)] at hx
  exact dvd_trans (dvd_mul_left D.ℓ 2) (local_root D hz hm (n := 2 * D.ℓ)
    (mul_ne_zero two_ne_zero D.prime.ℓ_prime.ne_zero) x hx)

/-- A missing factor downstairs has to be supplied by ramification. -/
theorem forced {a : FinitePlace D.Fmod} (hp : residueChar a ≠ 2)
    (ha : ¬ a.maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (q : ℕ) (hprime : q.Prime) (hq : q ∣ 6 ∨ q = D.ℓ)
    (hmiss : ¬ (q : ℤ) ∣ Scout18.ordAt a D.jmod) :
    q ∣ ramIdx D.Kt (D.V.sectFin a) := by
  let z := D.V.sectFin a
  let w : FinitePlace D.F := placeUnder (k := D.F) z
  have hza : FinitePlace.LiesOver z a := D.V.sectFin_liesOver a
  have hzw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hwa : FinitePlace.LiesOver w a := by
    haveI : z.maximalIdeal.asIdeal.LiesOver a.maximalIdeal.asIdeal := hza
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hzw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  let hm := mult D ha w hwa
  have hd : q ∣ relRamIdx z w * qOrderAt D.E hm := by
    rcases hq with h6 | rfl
    · exact dvd_mul_of_dvd_right (dvd_trans h6 (six D hp ha w hwa)) _
    · exact ell D hp ha w hwa z hzw
  change q ∣ ramIdx D.Kt z
  rw [ramIdx_eq_mul hzw, ramIdx_eq_mul hwa]
  rcases hprime.dvd_mul.mp hd with hr | ht
  · exact dvd_mul_of_dvd_right hr _
  have hval : (relRamIdx w a : ℤ) * Scout18.ordAt a D.jmod = -(qOrderAt D.E hm : ℤ) := by
    rw [← show Scout18.ordAt w D.E.j = (relRamIdx w a : ℤ) * Scout18.ordAt a D.jmod from ordAt_ext hwa D.jmod]
    rw [Scout18.ordAt, Realize.tate_order D.E w hm, log_exp]
  have hdiv : (q : ℤ) ∣ (relRamIdx w a : ℤ) * Scout18.ordAt a D.jmod := by
    rw [hval, dvd_neg]
    exact_mod_cast ht
  have hi : q ∣ relRamIdx w a := by
    exact_mod_cast ((Nat.prime_iff_prime_int.mp hprime).dvd_mul.mp hdiv).resolve_right hmiss
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _

end Iut.Bridge19
end


noncomputable section
namespace Iut.Bridge19
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Scout18 Grid18
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1800000

/-- Same shell cut as Scout18.radius_bad_large, using just the index divisibility. -/
theorem radius_ell {p : Nat.Primes} (hp : 5 ≤ (p : ℕ)) (v : FinitePlace D.Kt)
    (hv : residueChar v = p) (hd : D.ℓ ∣ ramIdx D.Kt v) :
    (3 : ℝ)/5 ≤ LocalConstruct.logShellRadius v p := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  obtain ⟨b, he⟩ := hd
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by
    have hpos := ramIdx_pos' v
    rw [he,h,mul_zero] at hpos
    omega)
  let k := (D.ℓ/4+1)*b
  have hr : (0 : ℝ) < ramIdx D.Kt v := by exact_mod_cast ramIdx_pos' v
  have lo : (1 : ℝ)/4 < (k : ℝ) / ramIdx D.Kt v := by
    rw [div_lt_div_iff₀ (by norm_num) hr, one_mul]
    have hn : ramIdx D.Kt v < k*4 := by
      rw [he, show k*4 = ((D.ℓ/4+1)*4)*b by unfold k; ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hb0
    exact_mod_cast hn
  have hi : (k : ℝ) / ramIdx D.Kt v ≤ 2/5 := by
    rw [div_le_div_iff₀ hr (by norm_num)]
    have hn : k*5 ≤ 2*ramIdx D.Kt v := by
      rw [he, show k*5 = ((D.ℓ/4+1)*5)*b by unfold k; ring, ← mul_assoc]
      exact Nat.mul_le_mul_right b (by omega)
    exact_mod_cast hn
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hcut : 1 / ((p : ℝ) - 1) < (k : ℝ) / ramIdx D.Kt v :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (by linarith)) lo
  exact le_trans (by linarith only [hi] : (3 : ℝ)/5 ≤ 1 - (k : ℝ) / ramIdx D.Kt v)
    (radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) k hcut)


/-- Additional lower bound only at unselected poles. The strongest applicable
    lower bound is counted once, even if several primes divide the index. -/
def pole (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  if 5 ≤ (p : ℕ) then
    if IsBadK D (sectPlace D.placeSect w) then 0
    else
      let v := fiberPlace D.Fmod w
      if v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 then 0
      else if ¬ (3:ℤ) ∣ Scout18.ordAt v D.jmod then 2/3
      else if ¬ (D.ℓ:ℤ) ∣ Scout18.ordAt v D.jmod then 3/5
      else if ¬ (2:ℤ) ∣ Scout18.ordAt v D.jmod then 1/2 else 0
  else 0

theorem pole_nonneg (p : Nat.Primes) (w : EE.loc D p) : 0 ≤ pole D p w := by
  unfold pole
  dsimp only
  split_ifs <;> norm_num

theorem local_bound (p : Nat.Primes) (w : EE.loc D p) :
    (2/5) * (if IsBadK D (sectPlace D.placeSect w) then Real.log p else 0) +
      extra D p w * Real.log p + pole D p w * Real.log p ≤
      LocalConstruct.logShellRadius (sectPlace D.placeSect w) p * Real.log p := by
  have old := local_total D p w
  unfold pole
  by_cases hp : 5 ≤ (p:ℕ)
  swap
  · rw [if_neg hp, zero_mul, add_zero]
    exact old
  rw [if_pos hp]
  by_cases hb : IsBadK D (sectPlace D.placeSect w)
  · simp only [if_pos hb, zero_mul, add_zero] at old ⊢
    exact old
  simp only [if_neg hb] at old ⊢
  by_cases ha : (fiberPlace D.Fmod w).maximalIdeal.valuation D.Fmod D.jmod ≤ 1
  · rw [if_pos ha, zero_mul, add_zero]
    exact old
  rw [if_neg ha, extra, if_pos hp, if_neg hb]
  dsimp only
  rw [if_neg ha,zero_mul,mul_zero,zero_add,zero_add]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  have hz := residueChar_sectPlace D.placeSect w
  have hn : residueChar (fiberPlace D.Fmod w) ≠ 2 := by
    rw [residueChar_fiberPlace]
    omega
  by_cases h3 : ¬ (3:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod
  · rw [if_pos h3]
    have hd := forced D hn ha 3 Nat.prime_three (Or.inl (by decide)) (by simpa using h3)
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 3) hp hd)
    norm_num
  rw [if_neg h3]
  by_cases hl : ¬ (D.ℓ:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod
  · rw [if_pos hl]
    exact radius_ell D hp _ hz (forced D hn ha D.ℓ D.prime.ℓ_prime (Or.inr rfl) hl)
  rw [if_neg hl]
  by_cases h2 : ¬ (2:ℤ) ∣ Scout18.ordAt (fiberPlace D.Fmod w) D.jmod
  · rw [if_pos h2]
    have hd := forced D hn ha 2 Nat.prime_two (Or.inl (by decide)) (by simpa using h2)
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 2) (by omega) hd)
    norm_num
  rw [if_neg h2]
  exact Origin.radius_nonneg hz

def poleAt : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * (pole D p w * Real.log p)

theorem poleAt_nonneg (t : RationalPlace) : 0 ≤ poleAt D t := by
  rcases t with p | _
  · refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _ _).le ?_
    exact mul_nonneg (pole_nonneg D p w) (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  · exact le_rfl

theorem row_bound (t : RationalPlace) :
    (2/5) * massAt D t + twoAt t + bonusAt D t + poleAt D t ≤ finiteRow D t := by
  by_cases ht : t = dyadic
  · subst t
    have hz : poleAt D dyadic = 0 := by simp [poleAt,pole,twoPrime]
    rw [hz,add_zero]
    exact row_total D _
  rw [twoAt,if_neg ht,add_zero]
  rcases t with p | _
  · rw [massAt,bonusAt,poleAt,finiteRow,primeMean,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w _
    rw [mul_left_comm (2/5),← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (local_bound D p w) (weight_pos _ _ _).le
  · simp [massAt,bonusAt,poleAt,finiteRow]

theorem pole_support : (Function.support (poleAt D)).Finite := by
  refine (finiteRow_support D).subset ?_
  intro t ht hz
  have hb : 0 < poleAt D t := (poleAt_nonneg D t).lt_of_ne ht.symm
  have ha := row_bound D t
  rw [hz] at ha
  linarith only [massAt_nonneg D t, two_nonneg t, bonusAt_nonneg D t, ha,hb]

def poleSum : ℝ := ∑ᶠ t, poleAt D t

theorem finite_bound :
    (2/5)*mass D + (1/2)*Real.log 2 + bonus D + poleSum D ≤ finiteMass D := by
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

  have hc : Function.HasFiniteSupport (poleAt D) := pole_support D
  have hab : Function.HasFiniteSupport (fun t => (2:ℝ)/5 * massAt D t + twoAt t + bonusAt D t) := ha.add hb
  rw [mass,bonus,poleSum,finiteMass, ← hs,mul_finsum, ← finsum_add_distrib hm hd,
    ← finsum_add_distrib ha hb, ← finsum_add_distrib hab hc]
  exact finsum_le_finsum' ((ha.add hb).add hc) (finiteRow_support D) (row_bound D)

def budget : ℝ := improved D + meanLabels D * poleSum D

theorem improved_le_budget : improved D ≤ budget D := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by unfold meanLabels; positivity) (finsum_nonneg (poleAt_nonneg D))

theorem budget_le : budget D ≤ logVol D (hullOf D (vcI D)) := by
  refine le_trans ?_ (volume_bounds D).1
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (finite_bound D) (Real.log Real.pi))
    (show 0 ≤ meanLabels D by unfold meanLabels; positivity)
  unfold budget improved jointBudget
  unfold meanLabels at h ⊢
  linarith only [h]

def limit : ℝ :=
  (2*(D.ℓ:ℝ)) * (budget D + EE.guaranteed D) / (sFactor (nC D) - 1)

theorem threshold_le : Grid18.threshold D ≤ limit D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (improved_le_budget D) le_rfl) (by positivity)

theorem limit_le : limit D ≤ Scope17.ceiling312 D := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr D.one_lt_wallS.le)
  exact mul_le_mul_of_nonneg_left (add_le_add (budget_le D)
    ((sandwich D).1.trans (sandwich D).2)) (by positivity)

theorem close (h : (dimF D:ℝ) * D.qPilot.logQ ≤ dimF D * limit D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (Scope17.target D 0).mpr
  rw [Scope17.rest,Source17.conservation]
  exact ((mul_le_mul_iff_right₀ (dim_pos D)).mp h).trans (limit_le D)

end Iut.Bridge19
end
