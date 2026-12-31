import ThetaVolume

/-! A ramification bound for the finite coefficient, including wild places. -/
noncomputable section
namespace Iut.Cap
open NumberField Wall WallEquiv LocalTheory BlindA BlindB Global21
open scoped Classical
set_option maxHeartbeats 1500000

/-- The coefficient of the radical for an upper bound N on the field degree. -/
def slope (N : ℕ) : ℝ := 1 - (N : ℝ)⁻¹

/-- The extra exponent from the logarithm, zero for p > N+1. -/
def steps (N : ℕ) (p : Nat.Primes) : ℝ :=
  (⌊Real.log ((p : ℝ) * N / ((p : ℝ) - 1)) / Real.log p⌋ : ℝ)

def extra (N : ℕ) (p : Nat.Primes) : ℝ := steps N p * Real.log p

def cap (N : ℕ) (p : Nat.Primes) : ℝ :=
  (if p = twoPrime then Real.log 2 else 0) + slope N * Real.log p + extra N p

theorem steps_nonneg {N : ℕ} (hN : 0 < N) (p : Nat.Primes) : 0 ≤ steps N p := by
  obtain ⟨n,hn,_⟩ := exists_floor_logLattice_eq p.2.two_le hN
  rw [steps,hn]
  positivity

theorem steps_mono {e N : ℕ} (he : 0 < e) (heN : e ≤ N) (p : Nat.Primes) :
    steps e p ≤ steps N p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
  have ht := sub_pos.mpr hp
  unfold steps
  apply Int.cast_le.mpr
  apply Int.floor_mono
  apply div_le_div_of_nonneg_right _ (Real.log_pos hp).le
  apply Real.log_le_log (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast heN)
    (by positivity)) ht.le

theorem steps_zero {N : ℕ} (hN : 0 < N) {p : Nat.Primes} (hp : N+1 < p.val) :
    steps N p = 0 := by
  refine le_antisymm ?_ (steps_nonneg hN p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt
  have hn : (N : ℝ) + 1 < p := by exact_mod_cast hp
  have ht := sub_pos.mpr hp1
  have hh : Real.log ((p : ℝ) * N / ((p : ℝ) - 1)) / Real.log p < 1 := by
    rw [div_lt_one (Real.log_pos hp1)]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_iff₀ ht]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  unfold steps
  exact_mod_cast Int.lt_add_one_iff.mp ((Int.floor_lt).mpr (by simpa using hh) :
    ⌊Real.log ((p : ℝ) * N / ((p : ℝ) - 1)) / Real.log p⌋ < (0 : ℤ) + 1)

section Local
open LocalConstruct PadicLogVolume
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p : Nat.Primes}

/-- Use the maximizing element of the shell in the outer lattice of IUT IV Prop. 1.2. -/
theorem radius_le (hv : residueChar v = p) :
    logShellRadius v p ≤
      (if p = twoPrime then (1 : ℝ) else 0) + slope (ramIdx K v) + steps (ramIdx K v) p := by
  obtain ⟨y, hy, hy0, _, heq⟩ := exists_isGreatest_logShellRadius hv
  have h2 : ordp K v 2 = if p = twoPrime then 1 else 0 := by
    split_ifs with h
    · have h' := ordp_residueChar v
      rw [hv,h] at h'
      simpa [twoPrime] using h'
    · have hn : p.val ≠ 2 := fun e => h (Subtype.ext e)
      unfold ordp
      rw [norm_two_eq_one p.2 (norm_natCast_lt_one_completion hv) (p.2.odd_of_ne_two hn),
        Real.log_one, neg_zero, zero_div]
  rw [← hv] at hy
  have h := ordp_nonneg_of_norm_le_one v _ (norm_div_le_one_of_mem_logShell v hy)
  have h2p := mul_ne_zero (two_ne_zero' (completionAt K v)) (residueChar_ne_zero' v)
  have hb := varpiB_ne_zero v
  rw [div_eq_mul_inv, LocalConstruct.ordp_mul _ _ _ hy0
    (inv_ne_zero (mul_ne_zero (inv_ne_zero h2p) hb)), ordp_inv,
    LocalConstruct.ordp_mul _ _ _ (inv_ne_zero h2p) hb, ordp_inv,
    LocalConstruct.ordp_mul _ _ _ two_ne_zero (residueChar_ne_zero' v),
    ordp_residueChar, ordp_varpiB, hv, h2, logLatticeB] at h
  rw [heq,slope,steps]
  linarith only [h]

theorem radius_unramified (hv : residueChar v = p) (hp : p ≠ twoPrime)
    (he : ramIdx K v = 1) : logShellRadius v p = 0 := by
  have h := radius_le hv
  have hp' : 1+1 < p.val := by
    have hn : p.val ≠ 2 := fun e => hp (Subtype.ext e)
    have := p.2.two_le
    omega
  rw [if_neg hp, he, steps_zero one_pos hp'] at h
  norm_num [slope] at h
  exact le_antisymm h (Origin.radius_nonneg hv)

theorem local_cap (hv : residueChar v = p) {N : ℕ} (he : ramIdx K v ≤ N) :
    logShellRadius v p * Real.log p ≤ cap N p := by
  have he0 := ramIdx_pos' v
  have hs : slope (ramIdx K v) ≤ slope N := by
    unfold slope
    rw [← one_div, ← one_div]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by exact_mod_cast he0)
      (by exact_mod_cast he)) _
  have h := (radius_le hv).trans (add_le_add (add_le_add le_rfl hs) (steps_mono he0 he p))
  refine (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)).trans_eq ?_
  unfold cap extra
  rw [add_mul,add_mul]
  split_ifs with hp
  · rw [hp]; norm_num [twoPrime]
  · rw [zero_mul]
end Local

variable (D : InitialThetaData.{0})

/-- A bound by the upper degree N at all primes without tameness. -/
theorem row_cap {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N) (p : Nat.Primes) :
    primeMean D p ≤ cap N p := by
  rw [primeMean]
  calc
    _ ≤ ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * cap N p :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (local_cap (residueChar_sectPlace D.placeSect w) ((ramIdx_le_finrank _).trans hN))
        (weight_pos _ _ _).le
    _ = _ := by rw [← Finset.sum_mul, weight_sum_one, one_mul]

theorem absent (p : Nat.Primes) (hp : 5 ≤ p.val) (h : ¬ active D p) :
    primeMean D p = 0 := by
  have hne : p ≠ twoPrime := fun e => by rw [e] at hp; norm_num [twoPrime] at hp
  refine Finset.sum_eq_zero fun w _ => ?_
  have he := ramIdx_pos' (sectPlace D.placeSect w)
  have hno : ¬ 2 ≤ ramIdx D.Kt (sectPlace D.placeSect w) := fun h2 => h ⟨hp,w,h2⟩
  rw [radius_unramified (residueChar_sectPlace D.placeSect w) hne (by omega),zero_mul,mul_zero]

theorem support_iff (p : Nat.Primes) (hp : 5 ≤ p.val) :
    primeMean D p ≠ 0 ↔ active D p := by
  constructor
  · exact fun h => by_contra fun hno => h (absent D p hp hno)
  · intro ha h
    have hl := row_lower D p ha
    rw [finiteRow,h,mul_zero] at hl
    exact (div_pos (Real.log_pos (by exact_mod_cast p.2.one_lt : (1 : ℝ) < p))
      (by norm_num : (0 : ℝ) < 2)).not_ge hl

/-- The actual set of primes ≥5 where at least one selected lift is ramified. -/
def ramified : Finset Nat.Primes :=
  (((finiteRow_support D).preimage (f := RationalPlace.finite)
    (fun _ _ _ _ h => RationalPlace.finite.inj h)).toFinset.filter fun p => 5 ≤ p.val)

theorem mem_ramified (p : Nat.Primes) : p ∈ ramified D ↔ active D p := by
  rw [ramified, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_preimage,
    Function.mem_support, finiteRow]
  exact ⟨fun h => (support_iff D p h.2).mp h.1,
    fun h => ⟨(support_iff D p h.1).mpr h,h.1⟩⟩

open Three21

/-- At 2 and 3 every selected lift contributes. At p ≥ 5 this is exactly
the radical of the ramified selected lifts. -/
def support : Finset Nat.Primes := insert twoPrime (insert threePrime (ramified D))

theorem mem_support (p : Nat.Primes) :
    p ∈ support D ↔ primeMean D p ≠ 0 := by
  rw [support, Finset.mem_insert, Finset.mem_insert, mem_ramified]
  by_cases h2 : p = twoPrime
  · subst p
    exact iff_of_true (Or.inl rfl) ((lt_of_lt_of_le (by positivity) (mean_two D)).ne')
  by_cases h3 : p = threePrime
  · subst p
    exact iff_of_true (Or.inr (Or.inl rfl)) ((lt_of_lt_of_le (by positivity) (mean_three D)).ne')
  have he2 : p.val ≠ 2 := fun e => h2 (Subtype.ext e)
  have he3 : p.val ≠ 3 := fun e => h3 (Subtype.ext e)
  obtain ⟨k,hk⟩ := p.2.odd_of_ne_two he2
  have h5 : 5 ≤ p.val := by have := p.2.two_le; omega
  rw [support_iff D p h5, or_iff_right h2, or_iff_right h3]

theorem mass_eq (S : Finset Nat.Primes) (hS : support D ⊆ S) :
    finiteMass D = ∑ p ∈ S, primeMean D p := by
  have hs : Function.support (finiteRow D) ⊆ ↑(S.image RationalPlace.finite) := by
    rintro (p|_) h
    · exact Finset.mem_image.mpr ⟨p,hS ((mem_support D p).mpr h),rfl⟩
    · exact False.elim (h rfl)
  rw [finiteMass,finsum_eq_sum_of_support_subset _ hs,Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ e => RationalPlace.finite.inj e

theorem sum_upper {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N) (S : Finset Nat.Primes) :
    ∑ p ∈ S, primeMean D p ≤ ∑ p ∈ S, cap N p :=
  Finset.sum_le_sum fun p _ => row_cap D hN p

theorem cover_upper {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N) (S : Finset Nat.Primes)
    (hS : support D ⊆ S) : finiteMass D ≤ ∑ p ∈ S, cap N p :=
  (mass_eq D S hS).trans_le (sum_upper D hN S)

/-- The exact set of auxiliary primes at which the logarithmic step term can occur. -/
def small (N : ℕ) : Finset Nat.Primes :=
  ((Set.finite_le_nat (N+1)).preimage (f := fun p : Nat.Primes => p.val) Nat.Primes.coe_nat_injective.injOn).toFinset.filter
    fun p => 5 ≤ p.val

def additive (N : ℕ) : ℝ :=
  cap N twoPrime + cap N threePrime + ∑ p ∈ small N, extra N p

theorem mass_upper {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N) :
    finiteMass D ≤ slope N * logRad (ramified D) + additive N := by
  have hn : 0 < N := lt_of_lt_of_le Module.finrank_pos hN
  have h5 (p : Nat.Primes) (hp : p ∈ ramified D) : 5 ≤ p.val := ((mem_ramified D p).mp hp).1
  have h2 (p : Nat.Primes) (hp : p ∈ ramified D) : p ≠ twoPrime := by
    have := h5 p hp
    intro e
    rw [e] at this
    norm_num [twoPrime] at this
  have ha : twoPrime ∉ insert threePrime (ramified D) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨by decide, fun h => h2 _ h rfl⟩
  have hb : threePrime ∉ ramified D := by
    intro h
    have := h5 _ h
    norm_num [threePrime] at this
  have hi : ∑ p ∈ ramified D, extra N p ≤ ∑ p ∈ small N, extra N p := by
    let A := (ramified D).filter (fun p => p.val ≤ N+1)
    have hA : ∑ p ∈ ramified D, extra N p = ∑ p ∈ A, extra N p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp h
      have hh : N+1 < p.val := lt_of_not_ge fun he => h (Finset.mem_filter.mpr ⟨hp,he⟩)
      rw [extra, steps_zero hn hh, zero_mul]
    rw [hA]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hp
      rw [small,Finset.mem_filter,Set.Finite.mem_toFinset]
      exact ⟨hs, h5 p hr⟩
    · exact fun p _ _ => mul_nonneg (steps_nonneg hn p) (Real.log_natCast_nonneg p.val)
  have hc : ∑ p ∈ ramified D, cap N p =
      slope N * logRad (ramified D) + ∑ p ∈ ramified D, extra N p := by
    rw [logRad, Real.log_prod (fun p _ => by exact_mod_cast p.2.ne_zero),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [cap, if_neg (h2 p hp), zero_add]
  apply (cover_upper D hN (support D) (Finset.Subset.refl _)).trans
  rw [support, Finset.sum_insert ha, Finset.sum_insert hb, hc, additive]
  linarith only [hi]

/-- Both estimates are independent of the multiplicities of the ramified primes. -/
theorem two_sided {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N) :
    B + logRad (ramified D) / (2*d D) ≤ finiteMass D ∧
    finiteMass D ≤ slope N * logRad (ramified D) + additive N := by
  refine ⟨?_,mass_upper D hN⟩
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (mul_pos (by norm_num) (dp D))]
  linarith only [radical D (ramified D) (fun p hp => (mem_ramified D p).mp hp)]

theorem volume_upper {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N) :
    V D ≤ meanLabels D * (slope N * logRad (ramified D) + additive N + archRate D) := by
  rw [volume_exact]
  exact mul_le_mul_of_nonneg_left (add_le_add (mass_upper D hN) le_rfl) (lp D).le

/-- The part of the finite coefficient away from the selected residue characteristics. -/
def outsideAt : RationalPlace → ℝ
  | .finite p => if p.val ∈ D.badChars then 0 else finiteRow D (.finite p)
  | .infinite => 0

def outside : ℝ := ∑ᶠ v, outsideAt D v

theorem outside_le : outside D ≤ finiteMass D := by
  have h (t : RationalPlace) : outsideAt D t ≤ finiteRow D t := by
    cases t with
    | infinite => exact le_rfl
    | finite p => rw [outsideAt]; split_ifs <;> first | exact le_rfl | exact row_nn D _
  refine finsum_le_finsum' ?_ (finiteRow_support D) h
  refine (finiteRow_support D).subset ?_
  rintro (p|_) ht heq
  · apply ht
    rw [outsideAt]
    split_ifs
    · rfl
    · exact heq
  · exact ht rfl

/-- Every selected lift away from the bad characteristics and S has index one.
No condition is imposed on the places over S itself. -/
def unramifiedOff (S : Finset Nat.Primes) : Prop :=
  ∀ p : Nat.Primes, p.val ∉ D.badChars → p ∉ S →
    ∀ w : EE.loc D p, ramIdx D.Kt (sectPlace D.placeSect w) = 1

theorem outside_exact (S : Finset Nat.Primes) (h2 : twoPrime ∈ S) (hS : unramifiedOff D S) :
    outside D = ∑ p ∈ S, if p.val ∈ D.badChars then 0 else primeMean D p := by
  have hs : Function.support (outsideAt D) ⊆ ↑(S.image RationalPlace.finite) := by
    rintro (p|_) h
    · by_cases hs : p ∈ S
      · exact Finset.mem_image.mpr ⟨p,hs,rfl⟩
      apply False.elim
      apply h
      rw [outsideAt]
      split_ifs with hp
      · rfl
      have hn : p ≠ twoPrime := fun e => hs (e.symm ▸ h2)
      rw [finiteRow, primeMean]
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [radius_unramified (residueChar_sectPlace D.placeSect w) hn
        (hS p hp hs w),zero_mul,mul_zero]
    · exact False.elim (h rfl)
  rw [outside,finsum_eq_sum_of_support_subset _ hs,Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ e => RationalPlace.finite.inj e

theorem outside_upper {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N)
    (S : Finset Nat.Primes) (h2 : twoPrime ∈ S) (hS : unramifiedOff D S) :
    outside D ≤ ∑ p ∈ S, cap N p := by
  rw [outside_exact D S h2 hS]
  refine le_trans (Finset.sum_le_sum ?_) (sum_upper D hN S)
  intro p _
  split_ifs
  · exact primeMean_nonneg D _
  · exact le_rfl

abbrev fivePrime : Nat.Primes := ⟨5,by decide⟩
abbrev sevenPrime : Nat.Primes := ⟨7,by decide⟩

theorem outside_235 {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N)
    (hS : unramifiedOff D {twoPrime,threePrime,fivePrime}) :
    outside D ≤ cap N twoPrime + cap N threePrime + cap N fivePrime := by
  have h := outside_upper D hN {twoPrime,threePrime,fivePrime} (by decide) hS
  rw [Finset.sum_insert (by decide : twoPrime ∉ ({threePrime,fivePrime} : Finset Nat.Primes)),
    Finset.sum_insert (by decide : threePrime ∉ ({fivePrime} : Finset Nat.Primes)),
    Finset.sum_singleton,←add_assoc] at h
  exact h

theorem outside_237 {N : ℕ} (hN : Module.finrank ℚ D.Kt ≤ N)
    (hS : unramifiedOff D {twoPrime,threePrime,sevenPrime}) :
    outside D ≤ cap N twoPrime + cap N threePrime + cap N sevenPrime := by
  have h := outside_upper D hN {twoPrime,threePrime,sevenPrime} (by decide) hS
  rw [Finset.sum_insert (by decide : twoPrime ∉ ({threePrime,sevenPrime} : Finset Nat.Primes)),
    Finset.sum_insert (by decide : threePrime ∉ ({sevenPrime} : Finset Nat.Primes)),
    Finset.sum_singleton,←add_assoc] at h
  exact h

end Iut.Cap
#print axioms Iut.Cap.volume_upper
#print axioms Iut.Cap.two_sided
#print axioms Iut.Cap.outside_235
#print axioms Iut.Cap.outside_237

noncomputable section
namespace Iut.Final22
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20 Global21
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1250000
open WithZero
def alpha : ℝ := 1 - 1/(D.ℓ:ℝ)

theorem alpha_pos : 0 < alpha D := by
  have he : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  exact sub_pos.mpr ((div_lt_one (ep D)).mpr (by linarith))

theorem margin : alpha D - 6*C D = (3*(D.ℓ:ℝ)+7)/(D.ℓ*(D.ℓ+5)) := by
  have he := ep D
  rw [alpha,C_eq]
  field_simp
  ring

theorem strict : 6*C D < alpha D := by
  have he := ep D
  rw [←sub_pos,margin]
  positivity

def pole (v : FinitePlace D.Fmod) : Prop :=
  ¬ v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1

/-- Detection is defined downstairs, without the chosen set or the volume. -/
def exposed (v : FinitePlace D.Fmod) : Prop :=
  Odd (residueChar v) ∧ pole D v ∧ ¬ (D.ℓ:ℤ) ∣ Scout18.ordAt v D.jmod

theorem selected {v : FinitePlace D.Fmod} (h : v ∈ D.VBad) : exposed D v := by
  let z := D.V.sectFin v
  let w := placeUnder (k := D.F) z
  have hz : FinitePlace.LiesOver z v := D.V.sectFin_liesOver v
  have hw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hl : FinitePlace.LiesOver w v := by
    haveI : z.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hz
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  have hb : w ∈ badPlacesOver D.F D.E D.VBad := ⟨v,h,hl⟩
  have hm := D.global.bad_multiplicative v h w hl
  refine ⟨D.global.bad_odd v h,?_,?_⟩
  · intro hv
    have hi : w.maximalIdeal.valuation D.F D.E.j ≤ 1 :=
      (valuation_algebraMap_le_one_iff hl D.jmod).mpr hv
    rw [Realize.tate_order _ w hm, ← exp_zero, exp_le_exp] at hi
    have hp : 0 < qOrderAt D.E hm := D.qOrder_pos w hb
    omega
  · intro hd
    have he : Scout18.ordAt w D.E.j = (relRamIdx w v : ℤ) * Scout18.ordAt v D.jmod :=
      Scout18.ordAt_ext hl D.jmod
    have hg : (D.ℓ:ℤ) ∣ Scout18.ordAt w D.E.j := he.symm ▸ dvd_mul_of_dvd_right hd _
    rw [Scout18.ordAt, Realize.tate_order D.E w hm, log_exp, dvd_neg] at hg
    have hg' : D.ℓ ∣ qOrderAt D.E hm := by exact_mod_cast hg
    exact (D.prime.ℓ_prime.coprime_iff_not_dvd.mp (D.coprime_qOrder w hb)) hg'

theorem exposed_ram {v : FinitePlace D.Fmod} (h : exposed D v) :
    D.ℓ ∣ ramIdx D.Kt (D.V.sectFin v) :=
  Bridge19.forced D (fun hh => Nat.not_odd_iff_even.mpr even_two (hh ▸ h.1))
    h.2.1 D.ℓ D.prime.ℓ_prime (Or.inr rfl) h.2.2

theorem exposed_credit (p : Nat.Primes) (w : EE.loc D p)
    (h : exposed D (fiberPlace D.Fmod w)) :
    alpha D ≤ LocalConstruct.logShellRadius (sectPlace D.placeSect w) p := by
  have ho := h.1
  rw [residueChar_fiberPlace] at ho
  exact (Local21.credit (residueChar_sectPlace D.placeSect w) ho D.prime.ℓ_prime
    D.prime.five_le (exposed_ram D h)).1


theorem sect_bad_iff (p : Nat.Primes) (w : EE.loc D p) :
    IsBadK D (sectPlace D.placeSect w) ↔ fiberPlace D.Fmod w ∈ D.VBad := by
  let v := fiberPlace D.Fmod w
  have hv : FinitePlace.LiesOver (sectPlace D.placeSect w) v := D.V.sectFin_liesOver _
  constructor
  · rintro ⟨u,hu,he⟩
    have eq : u = v := (eq_placeUnder_of_liesOver he).trans (eq_placeUnder_of_liesOver hv).symm
    change v ∈ D.VBad; rwa [←eq]
  · exact fun h => ⟨v,h,hv⟩

def mark (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  if exposed D (fiberPlace D.Fmod w) then Real.log p else 0

def raw : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * mark D p w

def outsideAt : RationalPlace → ℝ
  | .infinite => 0
  | .finite p => ∑ w : EE.loc D p, weight D.Fmod (.finite p) w *
      (if fiberPlace D.Fmod w ∈ D.VBad then 0 else mark D p w)

theorem decompose (t : RationalPlace) : raw D t = massAt D t + outsideAt D t := by
  rcases t with p | _
  · rw [raw,massAt,outsideAt,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sect_bad_iff]
    by_cases hw : fiberPlace D.Fmod w ∈ D.VBad
    · rw [if_pos hw,if_pos hw,mark,if_pos (selected D hw),mul_zero,add_zero]
    · rw [if_neg hw,if_neg hw,mul_zero,zero_add]
  · simp [raw,massAt,outsideAt]

theorem out_nonneg (t : RationalPlace) : 0 ≤ outsideAt D t := by
  rcases t with p | _
  · refine Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _ _).le ?_
    unfold mark
    split_ifs <;> first | exact le_rfl | exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem raw_nonneg (t : RationalPlace) : 0 ≤ raw D t := by
  rw [decompose]; exact add_nonneg (massAt_nonneg D _) (out_nonneg D _)

theorem row (t : RationalPlace) : alpha D * raw D t ≤ finiteRow D t := by
  rcases t with p | _
  · rw [raw,finiteRow,primeMean,Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
    unfold mark
    split
    · rename_i he
      exact mul_le_mul_of_nonneg_right (exposed_credit D p w he) (Real.log_natCast_nonneg _)
    · rw [mul_zero]
      exact mul_nonneg (Origin.radius_nonneg (residueChar_sectPlace D.placeSect w))
        (Real.log_natCast_nonneg _)
  · simp [raw,finiteRow]

theorem raw_support : Function.HasFiniteSupport (raw D) := by
  refine (finiteRow_support D).subset ?_
  intro t ht
  exact (lt_of_lt_of_le (mul_pos (alpha_pos D)
    (lt_of_le_of_ne (raw_nonneg D t) (Ne.symm ht))) (row D t)).ne'

theorem out_support : Function.HasFiniteSupport (outsideAt D) := by
  refine (raw_support D).subset ?_
  intro t ht
  have h := lt_of_le_of_ne (out_nonneg D t) (Ne.symm ht)
  exact (show 0 < raw D t by rw [decompose]; exact add_pos_of_nonneg_of_pos (massAt_nonneg D t) h).ne'

def polarRad : ℝ := ∑ᶠ t, raw D t
def omitted : ℝ := ∑ᶠ t, outsideAt D t

theorem split_radical : polarRad D = mass D + omitted D := by
  simp only [polarRad, mass, omitted, decompose]
  exact finsum_add_distrib (mass_support D) (out_support D)

theorem omitted_nn : 0 ≤ omitted D := finsum_nonneg (out_nonneg D)

theorem dyadic_null : raw D dyadic = 0 := by
  rw [dyadic, raw]
  refine Finset.sum_eq_zero fun w _ => ?_
  have he : ¬ exposed D (fiberPlace D.Fmod w) := by
    intro h
    have ht := h.1
    rw [residueChar_fiberPlace] at ht
    exact (Nat.not_odd_iff_even.mpr even_two) ht
  rw [mark, if_neg he, mul_zero]

def atTwo (t : RationalPlace) : ℝ := if t = dyadic then 2*Real.log 2 else 0

theorem floor_bound :
    alpha D * polarRad D + 2*Real.log 2 ≤ finiteMass D := by
  have ht : Function.HasFiniteSupport atTwo := by
    refine (Set.finite_singleton dyadic).subset ?_
    exact fun t h => by_contra fun hn => h (if_neg hn)
  have h2 : ∑ᶠ t, atTwo t = 2*Real.log 2 := by
    rw [finsum_eq_single atTwo dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  have hf : Function.HasFiniteSupport (fun t => alpha D * raw D t) :=
    (raw_support D).mul_right (fun _ => alpha D)
  rw [polarRad, mul_finsum, ← h2, ← finsum_add_distrib hf ht, finiteMass]
  refine finsum_le_finsum' (hf.add ht) (finiteRow_support D) ?_
  intro t
  dsimp only
  rw [atTwo]
  split
  · subst t; rw [dyadic_null,mul_zero,zero_add]; exact Three21.mean_two D
  · rw [add_zero]; exact row D _

/-- Multiplicity of the modular pole in the base normalization. -/
def mult (v : FinitePlace D.Fmod) := (Scout18.ordAt v D.jmod).natAbs

theorem lift_order {v : FinitePlace D.Fmod} {w : FinitePlace D.F}
    (hw : FinitePlace.LiesOver w v) (hm : HasMultiplicativeReductionAt D.E w) :
    qOrderAt D.E hm = relRamIdx w v * mult D v := by
  have he : Scout18.ordAt w D.E.j = (relRamIdx w v : ℤ) * Scout18.ordAt v D.jmod :=
    Scout18.ordAt_ext hw D.jmod
  have h := congrArg Int.natAbs he
  rw [Scout18.ordAt, Realize.tate_order _ w hm, log_exp] at h
  simpa [mult,Int.natAbs_mul] using h

/-- The full level, with relative rather than absolute ramification.
    No membership in VBad or assumption on the pole multiplicity. -/
theorem six_level {v : FinitePlace D.Fmod} (hp : residueChar v ≠ 2) (h : pole D v)
    {z : FinitePlace D.Kt} (hz : FinitePlace.LiesOver z v) :
    6*D.ℓ ∣ relRamIdx z v * mult D v := by
  let w := placeUnder (k := D.F) z
  have hw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hv : FinitePlace.LiesOver w v := by
    haveI : z.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hz
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  have hram : relRamIdx z v = relRamIdx z w * relRamIdx w v := by
    apply Nat.eq_of_mul_eq_mul_left (ramIdx_pos' v)
    rw [← ramIdx_eq_mul hz,ramIdx_eq_mul hw,ramIdx_eq_mul hv]
    ring
  have hn : Nat.Coprime 6 D.ℓ := by
    apply Nat.Coprime.symm
    apply D.prime.ℓ_prime.coprime_iff_not_dvd.mpr
    rw [show 6 = 2*3 from rfl]
    have h5 : 5 ≤ D.ℓ := D.prime.five_le
    intro he
    rcases D.prime.ℓ_prime.dvd_mul.mp he with h2 | h3
    · have : D.ℓ ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have : D.ℓ ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) h3; omega
  have hm := Bridge19.mult D h w hv
  rw [hram,mul_assoc,← lift_order D hv hm]
  exact hn.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right (Bridge19.six D hp h w hv) _)
    (Bridge19.ell D hp h w hv z hw)

def localIndex (t m : ℕ) := t / Nat.gcd t m

theorem supply {t m r : ℕ} (ht : 0 < t) (h : t ∣ r*m) : localIndex t m ∣ r := by
  let g := Nat.gcd t m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m ht
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right t m),
    Nat.dvd_div_iff_mul_dvd (dvd_mul_of_dvd_right (Nat.gcd_dvd_right t m) r),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left t m)]
  exact h

theorem pole_index {v : FinitePlace D.Fmod} (hp : residueChar v ≠ 2) (h : pole D v)
    {z : FinitePlace D.Kt} (hz : FinitePlace.LiesOver z v) :
    ramIdx D.Fmod v * localIndex (6*D.ℓ) (mult D v) ∣ ramIdx D.Kt z := by
  have hl : 0 < D.ℓ := D.prime.ℓ_prime.pos
  rw [ramIdx_eq_mul hz]
  exact Nat.mul_dvd_mul_left _ (supply (by positivity) (six_level D hp h hz))

theorem selected_degree {v : FinitePlace D.Fmod} (h : v ∈ D.VBad) :
    D.qDeg v = (mult D v:ℝ)/ramIdx D.Fmod v := by
  let z := D.V.sectFin v
  let w := placeUnder (k := D.F) z
  have hz : FinitePlace.LiesOver z v := D.V.sectFin_liesOver v
  have hw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hl : FinitePlace.LiesOver w v := by
    haveI : z.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hz
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  have hb : w ∈ badPlacesOver D.F D.E D.VBad := ⟨v,h,hl⟩
  have hn : 0 < relRamIdx w v := relRamIdx_pos hl
  have hq := D.qOrder_div_ramIdx w hb
  rw [←eq_placeUnder_of_liesOver hl] at hq
  have he : D.qOrder w hb = relRamIdx w v * mult D v :=
    lift_order D hl (D.global.bad_multiplicative v h w hl)
  rw [← hq, he,ramIdx_eq_mul hl,Nat.cast_mul,Nat.cast_mul]
  field_simp

theorem qrow (c : ℝ) (hc : ∀ v ∈ D.VBad, (mult D v:ℝ) ≤ c * ramIdx D.Fmod v)
    (t : RationalPlace) :
    2*D.ℓ * Sparse21.qCost D t ≤ c * massAt D t := by
  rcases t with p | _
  · have he := ep D
    rw [Sparse21.qCost_finite,mul_div_cancel₀ _ (by positivity),D.logQAt_eq_sum_qDeg,
      massAt,Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [sect_bad_iff, mul_left_comm c, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
    by_cases hw : fiberPlace D.Fmod w ∈ D.VBad
    · rw [if_pos hw, selected_degree D hw]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by exact_mod_cast ramIdx_pos' _)).mpr (hc _ hw))
        (Real.log_natCast_nonneg _)
    · simp [InitialThetaData.qDeg,hw]
  · simp [Sparse21.qCost_arch,massAt]

theorem qmax (c : ℝ) (hc : ∀ v ∈ D.VBad, (mult D v:ℝ) ≤ c * ramIdx D.Fmod v) :
    D.qPilot.logQ ≤ c * mass D := by
  have hf : Function.HasFiniteSupport (fun t => 2*(D.ℓ:ℝ) * Sparse21.qCost D t) :=
    (Sparse21.qCost_support D).mul_right (fun _ => 2*(D.ℓ:ℝ))
  have hg : Function.HasFiniteSupport (fun t => c * massAt D t) :=
    (show Function.HasFiniteSupport (massAt D) from mass_support D).mul_right (fun _ => c)
  have h := finsum_le_finsum' hf hg (qrow D c hc)
  rw [←mul_finsum,Sparse21.qCost_sum,←mul_finsum,mul_comm] at h
  rw [H_eq]
  exact h

/-- A sufficient test based entirely on orders of modular poles. -/
theorem via_poles (h : C D * D.qPilot.logQ ≤
    alpha D * (mass D + omitted D) + 2*Real.log 2 + Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) := by
  rw [←split_radical] at h
  exact (exact_criterion D).mpr
    (h.trans (add_le_add (floor_bound D) (R_lower D).le))

/-- If the average multiplicity, including the additional exposed places, is at
    most six, both inequalities hold. No restriction on ℓ or on the field degree. -/
theorem average_six (h : D.qPilot.logQ ≤ 6*(mass D + omitted D)) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  suffices ht : Corollary312Variant (concreteVariantData D) from ⟨ht,to_literal ht⟩
  apply via_poles
  have hn : 0 < mass D + omitted D := by linarith only [h,Hp D]
  linarith only [mul_lt_mul_of_pos_right (strict D) hn,
    mul_le_mul_of_nonneg_left h (C_pos D).le,pi_pos,Real.log_pos (by norm_num : (1:ℝ) < 2)]

theorem thin_orders (h : ∀ v ∈ D.VBad, mult D v ≤ 6 * ramIdx D.Fmod v) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  apply average_six
  have hm := qmax D 6 (by intro v hv; exact_mod_cast h v hv)
  linarith only [hm,omitted_nn D]

theorem necessary (h : ¬ Corollary312Variant (concreteVariantData D)) :
    6*(mass D+omitted D) < D.qPilot.logQ ∧
    (∃ v ∈ D.VBad, 6*ramIdx D.Fmod v < mult D v) ∧
    alpha D * polarRad D + 2*Real.log 2 + R D < C D * D.qPilot.logQ := by
  refine ⟨lt_of_not_ge fun hn => h (average_six D hn).1,?_,?_⟩
  · by_contra! hc
    exact h (thin_orders D hc).1
  · rw [exact_criterion,not_le] at h
    exact lt_of_le_of_lt (add_le_add (floor_bound D) le_rfl) h

/-- The diagnostic asks how much is still missing after counting every
    downstairs exposed pole exactly once. -/
def unaccounted := finiteMass D - (alpha D * polarRad D + 2*Real.log 2)
def requirement := C D * D.qPilot.logQ - (alpha D * polarRad D + 2*Real.log 2 + R D)
theorem leftover :
    0 ≤ unaccounted D ∧
    (Corollary312Variant (concreteVariantData D) ↔ requirement D ≤ unaccounted D) := by
  refine ⟨sub_nonneg.mpr (floor_bound D),?_⟩
  rw [exact_criterion,requirement,unaccounted]
  constructor <;> intro h <;> linarith only [h]
end Iut.Final22
end
#print axioms Iut.Final22.six_level
#print axioms Iut.Final22.pole_index
#print axioms Iut.Final22.exposed_credit
#print axioms Iut.Final22.selected
#print axioms Iut.Final22.selected_degree
#print axioms Iut.Final22.split_radical
#print axioms Iut.Final22.floor_bound
#print axioms Iut.Final22.qmax
#print axioms Iut.Final22.average_six
#print axioms Iut.Final22.thin_orders
#print axioms Iut.Final22.necessary
#print axioms Iut.Final22.leftover

noncomputable section
namespace Iut.Final22
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20 Global21
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1250000
structure EvenFive : Prop where
  level : D.ℓ = 5
  evenDeg : ∀ v ∈ D.VBad, ∃ a : ℤ, D.qDeg v = 2*(a:ℝ)
  tame : ∀ (p : Nat.Primes) (w : EE.loc D p), IsBadK D (sectPlace D.placeSect w) →
    ramIdx D.Kt (sectPlace D.placeSect w) ≤ p.val-2

theorem two_indices (h : EvenFive D) : nC D = 2 := by unfold nC; rw [h.level]

theorem pair (h : EvenFive D) (i j : Fin (nC D)) (hi : i.val = 0) (hj : j.val = 1)
    (p : Nat.Primes) (w : EE.loc D p) (hb : IsBadK D (sectPlace D.placeSect w)) :
    rootRate D i p w - rootDepth D i p w + (rootRate D j p w - rootDepth D j p w) = 1 := by
  let v := fiberPlace D.Fmod w
  let z := sectPlace D.placeSect w
  let x := ordp D.Kt z (D.qroot z)
  have hv : v ∈ D.VBad := (sect_bad_iff D p w).mp hb
  have hp : p.val ≠ 2 := by
    have ho := D.global.bad_odd _ hv
    unfold v at ho
    rw [residueChar_fiberPlace] at ho
    exact fun he => Nat.not_odd_iff_even.mpr even_two (he ▸ ho)
  have hn : Int.fract x ≠ 0 := by
    intro he
    obtain ⟨m,hm⟩ := Int.fract_eq_zero_iff.mp he
    exact D.not_integer_mul_ordp_qroot_of_bad z hb 1 (by simp) ⟨m, by simpa [x] using hm⟩
  obtain ⟨a,ha⟩ := h.evenDeg _ hv
  have hx : x = D.qDeg v/(2*D.ℓ) := D.ordp_qroot_sect v
  rw [ha,h.level] at hx
  have hd : 4*x = -x + (a:ℝ) := by norm_num at hx; linarith
  have hi' : rootRate D i p w = x := by rw [rootRate,ordp_pow',hi]; norm_num; rfl
  have hj' : rootRate D j p w = 4*x := by rw [rootRate,ordp_pow',hj]; norm_num; rfl
  rw [rootDepth_eq_floor D i p w hp (h.tame _ _ hb),
      rootDepth_eq_floor D j p w hp (h.tame _ _ hb),hi',hj']
  change Int.fract x + Int.fract (4*x) = 1
  rw [hd,Int.fract_add_intCast,Int.fract_neg hn]
  ring

theorem gap_pair (h : EvenFive D) (i j : Fin (nC D)) (hi : i.val = 0) (hj : j.val = 1)
    (t : RationalPlace) : gapHullAt D i t + gapHullAt D j t = massAt D t := by
  rcases t with p | _
  · rw [gapHullAt_single,gapHullAt_single,massAt,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [←mul_add,←add_mul]
    split
    · rename_i hb
      rw [pair D h i j hi hj p w hb,one_mul]
    · rename_i hg
      obtain ⟨hi1,hi2⟩ := depth_zero_of_good D i p w hg
      obtain ⟨hj1,hj2⟩ := depth_zero_of_good D j p w hg
      simp [hi1,hi2,hj1,hj2]
  · change (0:ℝ)+0=0; exact add_zero _

theorem gap_five (h : EvenFive D) : gap D = mass D / 2 := by
  let e := finCongr (two_indices D h).symm
  have he := Fintype.sum_equiv e (fun i => ∑ᶠ t, gapHullAt D (e i) t)
      (fun i => ∑ᶠ t, gapHullAt D i t) (fun i => rfl)
  rw [gap_eq,←he,Fin.sum_univ_two,← finsum_add_distrib (finite_support_gapHullAt D _)
    (finite_support_gapHullAt D _),show (nC D:ℝ) = 2 by exact_mod_cast two_indices D h]
  simp_rw [gap_pair D h (e 0) (e 1) rfl rfl]
  rfl

theorem need_five (h : EvenFive D) :
    need D = 3/20 * D.qPilot.logQ - mass D / 2 := by
  rw [need,meanDepth_eq,gap_five D h,two_indices D h,QPilotData.absLogQ,h.level]
  norm_num [sFactor,Finset.sum_range_succ]
  ring


def exterior : ℝ := meanLabels D * Cap.outside D + archMean D
def interior : ℝ := V D - exterior D

theorem interior_lb : meanLabels D * (alpha D * mass D) ≤ interior D := by
  have hf : Function.HasFiniteSupport (fun t => alpha D * massAt D t) :=
    (show Function.HasFiniteSupport (massAt D) from mass_support D).mul_right (fun _ => alpha D)
  have hg : Function.HasFiniteSupport (Cap.outsideAt D) := by
    refine (finiteRow_support D).subset ?_
    rintro (p|_) ht he
    · apply ht; simp [Cap.outsideAt,show finiteRow D (.finite p) = 0 from he]
    · exact ht rfl
  have hmain : alpha D * mass D + Cap.outside D ≤ finiteMass D := by
    rw [mass,mul_finsum,Cap.outside,← finsum_add_distrib hf hg,finiteMass]
    refine finsum_le_finsum' (hf.add hg) (finiteRow_support D) ?_
    rintro (p|_)
    · change _ + Cap.outsideAt D (.finite p) ≤ _
      rw [Cap.outsideAt]
      split
      · rw [add_zero]
        apply le_trans _ (row D (.finite p))
        rw [decompose]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (out_nonneg D _)) (alpha_pos D).le
      · rename_i he
        have hz : massAt D (.finite p) = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          have hn : ¬ IsBadK D (sectPlace D.placeSect w) := by
            intro hb
            obtain ⟨u,hu,hw⟩ := EE.above_bad D p w hb
            apply he
            rw [← residueChar_sectPlace D.placeSect w, residueChar_eq_of_liesOver hw]
            exact D.bad_residueChar_mem u hu
          rw [if_neg hn,mul_zero]
        simp [hz]
    · simp [Cap.outsideAt,massAt,finiteRow]
  rw [interior,exterior,exact_vol]
  linarith only [mul_le_mul_of_nonneg_left hmain (lp D).le]

theorem exterior_nonneg : 0 ≤ exterior D := by
  have hn : 0 ≤ Cap.outside D := by
    refine finsum_nonneg ?_
    rintro (p|_)
    · rw [Cap.outsideAt]; split <;> first | exact le_rfl | exact row_nn D _
    · exact le_rfl
  exact add_nonneg (mul_nonneg (lp D).le hn)
    ((mul_pos (lp D) pi_pos).le.trans (arch_bounds D).1)

theorem inside_five (h : EvenFive D) : 2*mass D ≤ interior D := by
  have hl := interior_lb D
  rw [meanLabels,two_indices D h,alpha,h.level] at hl
  norm_num at hl
  linarith only [hl]

theorem five_sufficient (h : EvenFive D) (hH : 3*D.qPilot.logQ ≤ 50*mass D) :
    need D ≤ interior D ∧ Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  have hi : need D ≤ interior D := by
    rw [need_five D h]
    linarith only [hH,inside_five D h]
  have ht := (need_exact D).mpr (hi.trans (sub_le_self _ (exterior_nonneg D)))
  exact ⟨hi,ht,to_literal ht⟩


open Three21

def localLimit (p : Nat.Primes) (B : ℕ) : Prop :=
  ∀ w : EE.loc D p, ramIdx D.Kt (sectPlace D.placeSect w) ≤ B

theorem row_small (p : Nat.Primes) (B k : ℕ) (he : localLimit D p B)
    (hB : 0 < B) (ht : (p:ℝ) * B / ((p:ℝ)-1) < (p:ℝ)^(k+1)) :
    (if p.val ∈ D.badChars then 0 else primeMean D p) ≤
      (if p = twoPrime then Real.log 2 else 0) + ((k:ℝ)+1) * Real.log p := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast p.2.one_lt
  have hp0 := Real.log_pos hp
  have hb := sub_pos.mpr hp
  have hx := Real.log_lt_log (by positivity) ht
  rw [Real.log_pow] at hx
  have hy : Cap.steps B p ≤ (k:ℝ) := by
    have hm : ⌊Real.log ((p:ℝ)*B/((p:ℝ)-1))/Real.log p⌋ ≤ (k:ℤ) := by
      apply Int.le_of_lt_add_one
      rw [Int.floor_lt,div_lt_iff₀ hp0]
      push_cast at hx ⊢
      exact hx
    unfold Cap.steps
    exact_mod_cast hm
  have hz : primeMean D p ≤ Cap.cap B p := by
    rw [primeMean]
    calc
      _ ≤ ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * Cap.cap B p :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (Cap.local_cap (residueChar_sectPlace D.placeSect w) (he w))
          (weight_pos _ _ _).le
      _ = _ := by rw [←Finset.sum_mul, weight_sum_one,one_mul]
  have hr : Cap.slope B ≤ 1 := sub_le_self _ (by positivity)
  have hl : (if p.val ∈ D.badChars then 0 else primeMean D p) ≤ primeMean D p := by
    split
    · exact primeMean_nonneg D p
    · exact le_rfl
  refine (hl.trans hz).trans ?_
  rw [Cap.cap,Cap.extra,add_assoc,←add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [hy,hr]) hp0.le)

structure SmallSupport : Prop where
  off : Cap.unramifiedOff D {twoPrime,threePrime,Cap.fivePrime}
  two : localLimit D twoPrime 30
  three : localLimit D threePrime 48
  five : localLimit D Cap.fivePrime 480

theorem upper235 (h : SmallSupport D) :
    Cap.outside D ≤ 7*Real.log 2 + 5*Real.log 3 + 5*Real.log 5 := by
  have h2 := row_small D twoPrime 30 5 h.two (by decide) (by norm_num [twoPrime])
  have h3 := row_small D threePrime 48 4 h.three (by decide) (by norm_num [threePrime])
  have h5 := row_small D Cap.fivePrime 480 4 h.five (by decide) (by norm_num [Cap.fivePrime])
  rw [Cap.outside_exact D _ (by simp) h.off,
    Finset.sum_insert (by decide : twoPrime ∉ ({threePrime,Cap.fivePrime} : Finset Nat.Primes)),
    Finset.sum_insert (by decide : threePrime ∉ ({Cap.fivePrime} : Finset Nat.Primes)),
    Finset.sum_singleton]
  rw [if_pos rfl] at h2
  rw [if_neg (by decide : threePrime ≠ twoPrime)] at h3
  rw [if_neg (by decide : Cap.fivePrime ≠ twoPrime)] at h5
  norm_num [twoPrime,threePrime,Cap.fivePrime] at h2 h3 h5 ⊢
  linarith only [h2,h3,h5]

theorem exterior_cap (h : EvenFive D) (hs : SmallSupport D) : exterior D < 20*Real.log 13 := by
  have hr : Real.sqrt 2 < 3/2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hπ : Real.sqrt 2 * Real.pi < 6 :=
    lt_of_lt_of_eq ((mul_lt_mul_of_pos_right hr Real.pi_pos).trans (mul_lt_mul_of_pos_left Real.pi_lt_four (by norm_num)))
      (by norm_num)
  have hl := Real.log_lt_log (by positivity) hπ
  have hn := Real.log_lt_log (by positivity : (0:ℝ) < 2^7*3^5*5^5*6)
    (by norm_num : (2:ℝ)^7*3^5*5^5*6 < 13^8)
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_pow] at hn
  have ha := (arch_bounds D).2
  rw [exterior,meanLabels,two_indices D h]
  rw [meanLabels,two_indices D h] at ha
  push_cast at ha hn ⊢
  linarith only [ha,hl,hn,upper235 D hs]


/-- Only local ramification, the selected support and its orders enter here.
    The existence of such data for the displayed elliptic curves is a paper argument. -/
def logA (n : ℕ) : ℝ := (15*(n:ℝ)+6)*Real.log 13
structure FamilyInput (n : ℕ) (y z : ℝ) : Prop extends EvenFive D, SmallSupport D where
  selected_log : mass D = Real.log 13 + z
  degree : D.qPilot.logQ = 2*(logA n + y)
  growth : logA n ≤ y
  short : 9*y ≤ 13*logA n
  radical_le : z ≤ y
  fourth : y ≤ 4*z

theorem family_result {n : ℕ} {y z : ℝ} (h : FamilyInput D n y z) (hn : 123 ≤ n) :
    exterior D < 20*Real.log 13 ∧
    20*Real.log 13 < logA n/90 - Real.log 13/2 ∧
    logA n/90 - Real.log 13/2 ≤ need D ∧ need D ≤ interior D ∧
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 13)
  refine ⟨exterior_cap D h.toEvenFive h.toSmallSupport,?_,?_,five_sufficient D h.toEvenFive ?_⟩
  · unfold logA
    have h' : (123:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hp,mul_le_mul_of_nonneg_right h' hp.le]
  · rw [need_five D h.toEvenFive,h.degree,h.selected_log]
    linarith only [h.short,h.radical_le]
  · rw [h.degree,h.selected_log]
    have hpos : 0 < logA n := by unfold logA; positivity
    linarith only [hp,hpos,h.growth,h.fourth]

/-- A single realization with such inputs refutes *exterior-only* domination. -/
theorem exclude_outside
    (h : ∃ (E : InitialThetaData.{0}) (n : ℕ) (y z : ℝ), 123 ≤ n ∧ FamilyInput E n y z) :
    ¬ (∀ E : InitialThetaData.{0}, need E ≤ exterior E) := by
  obtain ⟨E,n,y,z,hn,hh⟩ := h
  obtain ⟨h1,h2,h3,_⟩ := family_result E hh hn
  exact fun hyp => (h1.trans (h2.trans_le h3)).not_ge (hyp E)

end Iut.Final22
end
#print axioms Iut.Final22.gap_five
#print axioms Iut.Final22.need_five
#print axioms Iut.Final22.interior_lb
#print axioms Iut.Final22.five_sufficient
#print axioms Iut.Final22.exterior_cap
#print axioms Iut.Final22.family_result
#print axioms Iut.Final22.exclude_outside


/-! Uniform bounds on the log shell from an arbitrary ramification divisor. -/
noncomputable section
namespace Iut.Wild
open NumberField LocalConstruct Local21
open scoped Classical

/-- Apart from the first tie q = p - 1, all ties are divisible by p. -/
theorem peak_of_prime_to {p q : ℕ} (hp : Nat.Prime p)
    (hc : ¬ p ∣ q) (hne : q ≠ p - 1) : ∃ r, peak p q r := by
  have ex : ∃ k : ℕ, q < (p-1)*p^k := by
    refine ⟨q,lt_of_lt_of_le Nat.lt_two_pow_self ?_⟩
    have ht := hp.two_le
    exact le_trans (Nat.pow_le_pow_left ht q) (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨Nat.find ex, Nat.find_spec ex, fun i hi => ?_⟩
  refine lt_of_le_of_ne (le_of_not_gt (Nat.find_min ex hi)) ?_
  intro he
  cases i with
  | zero => exact hne (by simpa using he.symm)
  | succ i =>
    apply hc
    rw [← he, pow_succ, ← mul_assoc]
    exact dvd_mul_left _ _

variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p : Nat.Primes}
  {q : ℕ}

private lemma at_peak (hv : residueChar v = p) (ho : Odd p.val) (hq : 0 < q)
    (he : q ∣ ramIdx K v) {r : ℕ} (hr : peak p q r) (s : ℕ) :
    1 + (s:ℝ) - (p.val:ℝ)^s / q ≤ logShellRadius v p := by
  refine le_trans ?_ (shell_peak hv ho hq he hr)
  have hm : score p q r ≤ score p q s := by
    by_cases h : s = r
    · rw [h]
    · exact (min_score p.2 hr h).le
  have hm' : (p.val:ℝ)^r - r*(q:ℝ) ≤ (p.val:ℝ)^s - s*(q:ℝ) := by
    unfold score at hm
    exact_mod_cast hm
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  field_simp
  linarith only [hm']

/-- Wild ramification already supplies a radius of one, using the divisor p
itself and the unique dominant term of degree p. -/
theorem wild (hv : residueChar v = p) (ho : Odd p.val) (he : p.val ∣ ramIdx K v) :
    1 ≤ logShellRadius v p := by
  have hp : 3 ≤ p.val := by
    have := p.2.two_le
    obtain ⟨a,ha⟩ := ho
    omega
  have hr : peak p p 1 := by
    constructor
    · rw [pow_one]
      exact lt_mul_of_one_lt_left (by omega) (by omega)
    · intro i hi
      rw [show i = 0 by omega, pow_zero, mul_one]
      omega
  have h := shell_peak hv ho p.2.pos he hr
  rw [Nat.cast_one, pow_one, div_self (by exact_mod_cast p.2.ne_zero)] at h
  linarith only [h]

/-- If any divisor reaches p, the shell radius is at least one. -/
theorem large (hv : residueChar v = p) (ho : Odd p.val) (he : q ∣ ramIdx K v)
    (hpq : p.val ≤ q) : 1 ≤ logShellRadius v p := by
  by_cases h : p.val ∣ q
  · exact wild hv ho (dvd_trans h he)
  have hp := p.2.pos
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  obtain ⟨r,hr⟩ := peak_of_prime_to p.2 h (by omega)
  have hu := at_peak hv ho hq he hr 1
  rw [Nat.cast_one,pow_one] at hu
  have hh : (p.val:ℝ)/q ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hpq)
  linarith only [hu,hh]

/-- Every divisor of the ramification index other than the first tie gives
the full bound 1 - 1/q. The divisor may itself be wild. -/
theorem divisor (hv : residueChar v = p) (ho : Odd p.val) (he : q ∣ ramIdx K v)
    (hne : q ≠ p.val - 1) : 1 - 1/(q:ℝ) ≤ logShellRadius v p := by
  by_cases h : p.val ∣ q
  · exact le_trans (sub_le_self _ (by positivity)) (wild hv ho (dvd_trans h he))
  have hq : 0 < q := Nat.pos_of_dvd_of_pos he (ramIdx_pos' v)
  obtain ⟨r,hr⟩ := peak_of_prime_to p.2 h hne
  simpa using at_peak hv ho hq he hr 0

/-- At the first tie, taking the half-divisor guarantees the second bound. -/
theorem first_tie (hv : residueChar v = p) (ho : Odd p.val) (he : q ∣ ramIdx K v)
    (ht : q = p.val - 1) : 1 - 2/(q:ℝ) ≤ logShellRadius v p := by
  obtain ⟨k,hk⟩ := ho
  have h2 : q = k*2 := by omega
  have hq : 0 < q := Nat.pos_of_dvd_of_pos he (ramIdx_pos' v)
  have hd : k ∣ q := ⟨2,h2⟩
  have h := divisor hv ⟨k,hk⟩ (dvd_trans hd he) (by omega)
  rw [h2,Nat.cast_mul,Nat.cast_ofNat]
  have hk0 : 0 < k := by omega
  convert h using 1
  field_simp

/-- Uniform statement including all ties. -/
theorem radius (hv : residueChar v = p) (ho : Odd p.val) (he : q ∣ ramIdx K v) :
    1 - (if q = p.val - 1 then 2 else 1)/(q:ℝ) ≤ logShellRadius v p := by
  split_ifs with h
  · exact first_tie hv ho he h
  · exact divisor hv ho he h


/-- The power p^s never gives a tie at an odd prime. -/
theorem power (hv : residueChar v = p) (ho : Odd p.val) {s : ℕ}
    (he : p.val^s ∣ ramIdx K v) : (s:ℝ) ≤ logShellRadius v p := by
  have hp : 3 ≤ p.val := by
    have := p.2.two_le
    obtain ⟨a,ha⟩ := ho
    omega
  have hr : peak p (p.val^s) s := by
    constructor
    · exact lt_mul_of_one_lt_left (pow_pos p.2.pos _) (by omega)
    · intro i hi
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right p.2.one_le hi)
      rw [pow_succ,mul_comm (p.val^i)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos p.2.pos _)
  have h := shell_peak hv ho (pow_pos p.2.pos _) he hr
  rw [Nat.cast_pow, div_self (by exact_mod_cast pow_ne_zero s p.2.ne_zero)] at h
  linarith only [h]

/-- The integral part of log_p(e) is always present, including when the
maximal term of the logarithm is not unique. No divisibility by p is needed. -/
theorem power_le (hv : residueChar v = p) (ho : Odd p.val) {s : ℕ}
    (he : p.val^s ≤ ramIdx K v) : (s:ℝ) ≤ logShellRadius v p := by
  let e := ramIdx K v
  have he0 := ramIdx_pos' v
  by_cases h : ∃ j : ℕ, (p.val-1)*p.val^j = e
  · obtain ⟨j,hj⟩ := h
    have hl : e < p.val^(j+1) := by
      rw [← hj, pow_succ,mul_comm (p.val^j)]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt p.2.pos one_pos) (pow_pos p.2.pos _)
    have hs : s ≤ j := by
      by_contra! hn
      exact hl.not_ge ((Nat.pow_le_pow_right p.2.one_le hn).trans he)
    have hd : p.val^j ∣ e := by rw [← hj]; exact dvd_mul_left _ _
    exact le_trans (by exact_mod_cast hs) (power hv ho hd)
  have ex : ∃ k : ℕ, e < (p.val-1)*p.val^k := by
    refine ⟨e,lt_of_lt_of_le Nat.lt_two_pow_self ?_⟩
    have ht := p.2.two_le
    exact le_trans (Nat.pow_le_pow_left ht e) (Nat.le_mul_of_pos_left _ (by omega))
  have hh : peak p e (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun i hi => lt_of_le_of_ne (le_of_not_gt (Nat.find_min ex hi))
      (fun eq => h ⟨i,eq⟩)⟩
  have hu := at_peak hv ho he0 (dvd_refl _) hh s
  have ht : (p.val:ℝ)^s / ramIdx K v ≤ 1 :=
    (div_le_one (by exact_mod_cast he0)).mpr (by exact_mod_cast he)
  linarith only [hu,ht]

theorem log_degree (hv : residueChar v = p) (ho : Odd p.val) :
    Real.log (ramIdx K v) < (logShellRadius v p + 1) * Real.log p := by
  let e := ramIdx K v
  have ex : ∃ k : ℕ, e < p.val^k :=
    ⟨e,lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left p.2.two_le e)⟩
  have h := Nat.find_spec ex
  have hpos : 0 < Nat.find ex := Nat.pos_of_ne_zero (fun hn => by
    rw [hn,pow_zero] at h
    exact not_lt_of_ge (show 1 ≤ e from ramIdx_pos' v) h)
  let k := Nat.find ex - 1
  have hk : k + 1 = Nat.find ex := Nat.sub_add_cancel hpos
  have hlo : p.val^k ≤ e := le_of_not_gt (Nat.find_min ex (by omega : k < Nat.find ex))
  rw [← hk] at h
  have hlog := Real.log_lt_log (by exact_mod_cast ramIdx_pos' v :
    (0:ℝ) < ramIdx K v) (show (ramIdx K v:ℝ) < (p.val:ℝ)^(k+1) by exact_mod_cast h)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  exact hlog.trans_le (mul_le_mul_of_nonneg_right (add_le_add (power_le hv ho hlo) le_rfl)
    (Real.log_natCast_nonneg p.val))


/-- All ramification, whether visible in any one prime divisor or spread across
several of them, earns a strict half logarithm. -/
theorem log_credit (hv : residueChar v = p) (hp : 5 ≤ p.val)
    (he : 2 ≤ ramIdx K v) :
    Real.log (ramIdx K v) / 2 < logShellRadius v p * Real.log p := by
  have ho := p.2.odd_of_ne_two (by omega)
  have hl := Real.log_natCast_nonneg p.val
  by_cases h : p.val ≤ ramIdx K v
  · have hx := large hv ho (dvd_refl _) h
    linarith only [log_degree hv ho,mul_le_mul_of_nonneg_right hx hl]
  have hh : Real.log (ramIdx K v) < Real.log p := Real.log_lt_log
    (by exact_mod_cast ramIdx_pos' v) (by exact_mod_cast lt_of_not_ge h)
  have hr : 1/2 ≤ logShellRadius v p := by
    by_cases heq : ramIdx K v = p.val - 1
    · have h4 : 4 ≤ ramIdx K v := by omega
      have hf : (2:ℝ)/ramIdx K v ≤ 1/2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
        exact_mod_cast h4
      linarith only [hf,first_tie hv ho (dvd_refl _) heq]
    · have hf : (1:ℝ)/ramIdx K v ≤ 1/2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he)
      linarith only [hf,divisor hv ho (dvd_refl _) heq]
  linarith only [hh,mul_le_mul_of_nonneg_right hr hl]

end Iut.Wild
#print axioms Iut.Wild.divisor
#print axioms Iut.Wild.large
#print axioms Iut.Wild.radius
#print axioms Iut.Wild.power_le
#print axioms Iut.Wild.log_degree
#print axioms Iut.Wild.log_credit

noncomputable section
namespace Iut.Final22
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20 Global21
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1250000
/-- Extra possible loss at the first tie q = p-1 only. -/
def tie (p : Nat.Primes) (e t m : ℕ) : ℝ :=
  if e*localIndex t m = p.val-1 then (e:ℝ)/(e*localIndex t m:ℕ) else 0

theorem contact {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p : Nat.Primes}
    (hv : residueChar v = p) (ho : Odd p.val)
    {e t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (hd : e * localIndex t m ∣ ramIdx K v) :
    (e:ℝ) ≤ (e:ℝ)*LocalConstruct.logShellRadius v p + (m:ℝ)/t + tie p e t m := by
  let q := e * localIndex t m
  have hq : 0 < q := Nat.pos_of_dvd_of_pos hd (ramIdx_pos' v)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hg := Nat.gcd_pos_of_pos_left m ht
  have hqg : (q:ℝ) * (Nat.gcd t m:ℝ) = (e:ℝ)*t := by
    exact_mod_cast (show q * Nat.gcd t m = e*t by
      rw [show q = _ from rfl,mul_assoc,localIndex,Nat.div_mul_cancel (Nat.gcd_dvd_left t m)])
  have hle : (e:ℝ)/q ≤ (m:ℝ)/t := by
    rw [div_le_div_iff₀ hq' (by positivity)]
    linarith only [hqg,mul_le_mul_of_nonneg_left (show (Nat.gcd t m:ℝ) ≤ m by
      exact_mod_cast Nat.gcd_le_right t hm) hq'.le]
  unfold tie
  split
  · rename_i h
    have hh := mul_le_mul_of_nonneg_left (Wild.first_tie hv ho hd h) (Nat.cast_nonneg (α := ℝ) e)
    change (e:ℝ) * (1-2/(q:ℝ)) ≤ _ at hh
    rw [mul_sub,← mul_div_assoc,mul_one] at hh
    rw [mul_comm (e:ℝ) 2, mul_div_assoc 2] at hh
    change (e:ℝ) ≤ _ + (e:ℝ)/(q:ℝ)
    linarith only [hh,hle]
  · rename_i h
    have hh := mul_le_mul_of_nonneg_left (Wild.divisor hv ho hd h) (Nat.cast_nonneg (α := ℝ) e)
    change (e:ℝ) * (1-1/(q:ℝ)) ≤ _ at hh
    rw [mul_sub,← mul_div_assoc,mul_one] at hh
    linarith only [hh,hle]

theorem elliptic_indices {v : FinitePlace D.Fmod} (h : ¬ pole D v)
    {z : FinitePlace D.Kt} (hz : FinitePlace.LiesOver z v) :
    ramIdx D.Fmod v * localIndex 3 (mult D v) ∣ ramIdx D.Kt z ∧
    ramIdx D.Fmod v * localIndex 2 (Scout18.ordAt v (D.jmod - 1728)).natAbs ∣ ramIdx D.Kt z := by
  let w := placeUnder (k := D.F) z
  have hw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hv : FinitePlace.LiesOver w v := by
    haveI : z.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hz
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  have hi : v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 := not_not.mp h
  have hf : w.maximalIdeal.valuation D.F D.E.j ≤ 1 :=
    (valuation_algebraMap_le_one_iff hv D.jmod).mpr hi
  obtain ⟨h3,h2⟩ := Scout18.theta_divisibilities D w hf
  have hx : algebraMap D.Fmod D.F D.jmod = D.E.j := rfl
  rw [←hx,Scout18.ordAt_ext hv] at h3
  rw [←hx,←map_ofNat (algebraMap D.Fmod D.F) 1728,← map_sub,Scout18.ordAt_ext hv] at h2
  have d3 : 3 ∣ relRamIdx w v * mult D v := by
    have ha := Int.natAbs_dvd_natAbs.mpr h3
    rw [Int.natAbs_mul] at ha
    exact ha
  have d2 : 2 ∣ relRamIdx w v * (Scout18.ordAt v (D.jmod - 1728)).natAbs := by
    have ha := Int.natAbs_dvd_natAbs.mpr h2
    rw [Int.natAbs_mul] at ha
    exact ha
  rw [ramIdx_eq_mul hw,ramIdx_eq_mul hv]
  exact ⟨dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (supply (by decide) d3)) _,
    dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (supply (by decide) d2)) _⟩


#print axioms contact
#print axioms elliptic_indices
end Iut.Final22
end

noncomputable section
namespace Iut.Final22
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20 Global21
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1250000

theorem need_eq :
    need D = meanLabels D * (C D * D.qPilot.logQ) - gap D := by
  have hl := lp D
  have he := ep D
  rw [need,meanDepth_eq,C,H_eq]
  field_simp
  ring

theorem exterior_criterion :
    need D ≤ exterior D ↔ C D * D.qPilot.logQ ≤ Cap.outside D + R D := by
  have hl := lp D
  rw [need_eq,exterior,R]
  constructor
  · intro h
    apply (mul_le_mul_iff_right₀ hl).mp
    rw [mul_add,mul_div_cancel₀ _ hl.ne']
    linarith only [h]
  · intro h
    have h' := mul_le_mul_of_nonneg_left h hl.le
    rw [mul_add,mul_div_cancel₀ _ hl.ne'] at h'
    linarith only [h']

/-- The external height estimate and the global contact estimate are arguments,
    neither is asserted as a new axiom. X is the full or the exterior finite mass. -/
theorem transfer {h a X B K u : ℝ}
    (height : (1-u)*h-K ≤ a)
    (contacts : a ≤ X + (5/6+1/(6*(D.ℓ:ℝ)))*h + B) :
    (1/6 - 1/(6*(D.ℓ:ℝ)) - u)*h ≤ X + B + K := by
  linarith only [height,contacts]

def delta : ℝ :=
  1/6 - 1/(6*(D.ℓ:ℝ)) - 1/(4*D.ℓ+2) - C D

theorem delta_eq : delta D =
    (6*(D.ℓ:ℝ)^2+4*D.ℓ+14)/(6*D.ℓ*(D.ℓ+5)*(4*D.ℓ+2)) := by
  have he := ep D
  rw [delta,C_eq]
  field_simp
  ring

theorem delta_pos : 0 < delta D := by
  have he := ep D
  rw [delta_eq]
  positivity

theorem comparison {h a X B K : ℝ} (hh : D.qPilot.logQ ≤ h)
    (height : (1-1/(4*(D.ℓ:ℝ)+2))*h-K ≤ a)
    (contacts : a ≤ X + (5/6+1/(6*(D.ℓ:ℝ)))*h + B) :
    C D * D.qPilot.logQ + delta D * h ≤ X + B + K := by
  rw [delta]
  linarith only [transfer D height contacts, mul_le_mul_of_nonneg_left hh (C_pos D).le]

theorem large_height {h a B K : ℝ} (hh : D.qPilot.logQ ≤ h)
    (height : (1-1/(4*(D.ℓ:ℝ)+2))*h-K ≤ a)
    (contacts : a ≤ finiteMass D + (5/6+1/(6*(D.ℓ:ℝ)))*h + B)
    (large : B + K ≤ delta D * h + R D) :
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  suffices h₁ : Corollary312Variant (concreteVariantData D) from ⟨h₁,to_literal h₁⟩
  apply (exact_criterion D).mpr
  linarith only [comparison D hh height contacts,large]

theorem large_exterior {h a B K : ℝ} (hh : D.qPilot.logQ ≤ h)
    (height : (1-1/(4*(D.ℓ:ℝ)+2))*h-K ≤ a)
    (contacts : a ≤ Cap.outside D + (5/6+1/(6*(D.ℓ:ℝ)))*h + B)
    (large : B + K ≤ delta D * h + R D) :
    need D ≤ exterior D ∧ Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  have hb : C D * D.qPilot.logQ ≤ Cap.outside D + R D := by
    linarith only [comparison D hh height contacts,large]
  have ht := (exact_criterion D).mpr <| hb.trans (add_le_add_left (Cap.outside_le D) _)
  exact ⟨(exterior_criterion D).mpr hb,ht,to_literal ht⟩

theorem exceptional_height {h a B K : ℝ} (hh : D.qPilot.logQ ≤ h)
    (height : (1-1/(4*(D.ℓ:ℝ)+2))*h-K ≤ a)
    (contacts : a ≤ finiteMass D + (5/6+1/(6*(D.ℓ:ℝ)))*h + B)
    (fail : ¬ Corollary312Variant (concreteVariantData D)) :
    h < (B + K - R D) / delta D := by
  rw [lt_div_iff₀ (delta_pos D)]
  have hs : ¬ B + K ≤ delta D * h + R D :=
    fun hl => fail (large_height D hh height contacts hl).1
  linarith only [hs]

theorem varying_rate {h a X B K u ε : ℝ} (hh : D.qPilot.logQ ≤ h)
    (height : (1-u)*h-K ≤ a)
    (contacts : a ≤ X + (5/6+1/(6*(D.ℓ:ℝ)))*h + B)
    (hu : u ≤ 1/10) (budget : B+K ≤ (ε-u)*D.qPilot.logQ) :
    (C D - ε)*D.qPilot.logQ ≤ X := by
  have he : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hq : 1/(6*(D.ℓ:ℝ)) ≤ 1/30 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos : 0 ≤ 1/6 - 1/(6*(D.ℓ:ℝ)) - u := by linarith only [hu,hq]
  have hal : C D < 1/6 - 1/(6*(D.ℓ:ℝ)) := by
    have hx := strict D
    rw [alpha] at hx
    rw [show 1/(6*(D.ℓ:ℝ)) = (1/(D.ℓ:ℝ))/6 from by ring]
    linarith only [hx]
  linarith only [transfer D height contacts,mul_le_mul_of_nonneg_left hh hpos,
    mul_lt_mul_of_pos_right hal (Hp D),budget]
end Iut.Final22
end
#print axioms Iut.Final22.need_eq
#print axioms Iut.Final22.exterior_criterion
#print axioms Iut.Final22.transfer
#print axioms Iut.Final22.delta_pos
#print axioms Iut.Final22.comparison
#print axioms Iut.Final22.large_height
#print axioms Iut.Final22.large_exterior
#print axioms Iut.Final22.exceptional_height
#print axioms Iut.Final22.varying_rate

noncomputable section
namespace Iut.Final22
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20 Global21
open scoped Classical
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1250000

/-- For large p the exceptional equality can only occur at one of at most
    6d integers, even if the level varies. -/
theorem tie_candidates {l d e m p : ℕ} (hl : l.Prime) (he : 0 < e) (hed : e ≤ d)
    (hp : 6*d + 1 < p) (ht : e * localIndex (6*l) m = p - 1) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 6*d ∧ p = c*l+1 := by
  have hd : (p-1) ∣ e*6*l := by
    rw [←ht,mul_assoc]
    exact Nat.mul_dvd_mul_left _ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hle : e*6 ≤ 6*d := by omega
  have hdiv : l ∣ p-1 := by
    by_contra hn
    have hu := (hl.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right hd
    have hn' := Nat.le_of_dvd (by omega) hu
    omega
  have hpos := hl.pos
  have hu := Nat.le_of_dvd (by positivity) hd
  obtain ⟨c,hc⟩ := hdiv
  rw [mul_comm] at hc
  rw [hc] at hu
  refine ⟨c,?_,(Nat.le_of_mul_le_mul_right hu hpos).trans hle,by omega⟩
  by_contra! h
  rw [show c=0 by omega,zero_mul] at hc
  omega

theorem C_lower : (1:ℝ)/20 ≤ C D := by
  have he : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  rw [C_eq,div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ((D.ℓ:ℝ)-5)]

/-- Converts a slope bound into the fraction of the actual excess depth covered.
    It does not require a lower bound on the depth. -/
theorem rate_of_slope {X η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (slope : (C D - η/20)*D.qPilot.logQ ≤ X) :
    (1-η)*need D ≤ meanLabels D * X + archMean D := by
  have hn : (1-η)*C D ≤ C D - η/20 := by
    linarith only [mul_le_mul_of_nonneg_left (C_lower D) hη]
  have ht := (mul_le_mul_of_nonneg_right hn (Hp D).le).trans slope
  have hp := mul_nonneg (sub_nonneg.mpr hη') (gap_pos D).le
  have ha := (mul_pos (lp D) pi_pos).le.trans (arch_bounds D).1
  rw [need_eq]
  linarith only [mul_le_mul_of_nonneg_left ht (lp D).le,hp,ha]

theorem relative_rate {h a X B K u η : ℝ} (hh : D.qPilot.logQ ≤ h)
    (height : (1-u)*h-K ≤ a)
    (contacts : a ≤ X + (5/6+1/(6*(D.ℓ:ℝ)))*h + B)
    (hu : u ≤ 1/10) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (budget : B+K ≤ (η/20-u)*D.qPilot.logQ) :
    (1-η)*need D ≤ meanLabels D * X + archMean D :=
  rate_of_slope D hη hη' (varying_rate D hh height contacts hu budget)

end Iut.Final22
end
#print axioms Iut.Final22.tie_candidates
#print axioms Iut.Final22.C_lower
#print axioms Iut.Final22.rate_of_slope
#print axioms Iut.Final22.relative_rate

