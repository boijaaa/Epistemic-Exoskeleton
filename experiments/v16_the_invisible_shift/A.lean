import ClockTheta

/-! The same square root of −1 in the initial field supplies an enlarged
fractional ideal in every dyadic log shell. The resulting global volume is
additional to the lower bound from the selected bad places. -/

noncomputable section
namespace Iut.BlindA
open NumberField Wall WallEquiv LocalTheory Origin

variable (D : InitialThetaData.{0})

abbrev twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩
abbrev dyadic : RationalPlace := .finite twoPrime

section Local
open LocalConstruct PadicLogVolume

/-- A global element has exactly half the order of 2 at every finite place. -/
theorem global_half_order :
    ∃ b : D.Kt, b ≠ 0 ∧ ∀ v : FinitePlace D.Kt,
      ordp D.Kt v (algebraMap D.Kt (completionAt D.Kt v) b) = ordp D.Kt v 2 / 2 := by
  obtain ⟨r, hr⟩ := D.global.sqrt_neg_one
  let i := algebraMap D.F D.Kt r
  have hi : i * i = -1 := by
    unfold i
    rw [← map_mul, ← hr, map_neg, map_one]
  have hi0 : i ≠ 0 := by
    intro h
    rw [h, mul_zero] at hi
    exact one_ne_zero (neg_eq_zero.mp hi.symm)
  have hb : (1+i)^2 = 2*i := by
    rw [add_sq, sq i, hi]
    ring
  refine ⟨1+i, fun h => ?_, ?_⟩
  · rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hb
    exact mul_ne_zero two_ne_zero hi0 hb.symm
  intro v
  let f := algebraMap D.Kt (completionAt D.Kt v)
  have hf : f i ≠ 0 := (map_ne_zero_iff f f.injective).mpr hi0
  have hfi : (f i)^2 = -1 := by rw [sq, ← map_mul, hi, map_neg, map_one]
  have hunit : ordp D.Kt v (f i) = 0 := by
    have h := ordp_pow' v (f i) 2
    rw [hfi, show ordp D.Kt v (-1) = 0 by simp [ordp], Nat.cast_ofNat] at h
    linarith only [h]
  have he : (f (1+i))^2 = 2 * f i := by rw [← map_pow, hb, map_mul, map_ofNat]
  have h := ordp_pow' v (f (1+i)) 2
  rw [he, LocalConstruct.ordp_mul _ _ _ two_ne_zero hf, hunit, Nat.cast_ofNat] at h
  change ordp D.Kt v (f (1+i)) = ordp D.Kt v 2 / 2
  linarith only [h]

/-- A single nonzero global multiplier of valuation −ord_v(2)/2
takes the local integer ball into the log shell at every finite place. -/
theorem all_shells :
    ∃ a : D.Kt, a ≠ 0 ∧ ∀ (v : FinitePlace D.Kt) (p : Nat.Primes), residueChar v = p →
      let x := algebraMap D.Kt (completionAt D.Kt v) a
      ordp D.Kt v x = -(ordp D.Kt v 2 / 2) ∧
      ∀ u : completionAt D.Kt v, ‖u‖ ≤ 1 → x*u ∈ Iut.logShell (completionAt D.Kt v) p := by
  obtain ⟨b,hb,hord⟩ := global_half_order D
  refine ⟨2⁻¹*b, mul_ne_zero (inv_ne_zero two_ne_zero) hb, ?_⟩
  intro v p hv
  let f := algebraMap D.Kt (completionAt D.Kt v)
  have hb' : f b ≠ 0 := (map_ne_zero_iff f f.injective).mpr hb
  let x := f (2⁻¹*b)
  have hx : x ≠ 0 := (map_ne_zero_iff f f.injective).mpr (mul_ne_zero (inv_ne_zero two_ne_zero) hb)
  have hxo : ordp D.Kt v x = -(ordp D.Kt v 2 / 2) := by
    unfold x
    rw [map_mul, map_inv₀, map_ofNat, LocalConstruct.ordp_mul _ _ _
      (inv_ne_zero two_ne_zero) hb', ordp_inv, hord v]
    ring
  refine ⟨hxo, ?_⟩
  intro u hu
  by_cases hp : (p : ℕ) = 2
  case neg =>
    have hpk := norm_natCast_lt_one_completion hv
    have h2 : ordp D.Kt v 2 = 0 := by
      unfold ordp
      rw [norm_two_eq_one p.2 hpk (p.2.odd_of_ne_two hp),Real.log_one,neg_zero,zero_div]
    have hnorm := norm_eq_rpow_ordp v hx
    rw [hxo,h2,zero_div,neg_zero,Real.rpow_zero] at hnorm
    apply closedBall_subset_logShell p.2 hpk
    change x*u ∈ Metric.closedBall (0 : completionAt D.Kt v) 1
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,hnorm,one_mul]
    exact hu
  have hpe : p = twoPrime := Subtype.ext hp
  subst p
  have h2 : ordp D.Kt v 2 = 1 := by
    have h := ordp_residueChar v
    rw [hv] at h
    simpa [twoPrime] using h
  rw [h2] at hxo
  change x*u ∈ Iut.logShell (completionAt D.Kt v) 2
  let y := (2 * 2) * x
  have h22 : (2 * 2 : completionAt D.Kt v) ≠ 0 := mul_ne_zero two_ne_zero two_ne_zero
  have hy : y ≠ 0 := mul_ne_zero h22 hx
  have hyo : ordp D.Kt v y = 3/2 := by
    unfold y
    rw [LocalConstruct.ordp_mul _ _ _ h22 hx, LocalConstruct.ordp_mul _ _ _ two_ne_zero
      two_ne_zero, h2, hxo]
    norm_num
  have hpk : ‖(2 : completionAt D.Kt v)‖ < 1 := by
    simpa [twoPrime] using norm_natCast_lt_one_completion hv
  have hnorm : ‖y*u‖ ≤ ‖(2 : completionAt D.Kt v)‖ ^ ((3 : ℝ)/2) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) hu).trans ?_
    have h := norm_eq_rpow_ordp v hy
    rw [hv,hyo] at h
    simpa [twoPrime] using h.le
  have ht : 1 / (((2 : ℕ) : ℝ) - 1) < 3/2 := by norm_num
  have hpk' : ‖((2 : ℕ) : completionAt D.Kt v)‖ < 1 := by simpa using hpk
  have hnorm' : ‖y*u‖ ≤ ‖((2 : ℕ) : completionAt D.Kt v)‖ ^ ((3 : ℝ)/2) := by
    simpa using hnorm
  obtain ⟨c,hc,he⟩ := exists_padicLog_eq_of_norm_le_rpow Nat.prime_two hpk' ht hnorm'
  refine ⟨1+c, ?_, ?_⟩
  · simpa using hc.trans_lt (Real.rpow_lt_one (norm_nonneg _) hpk' (by norm_num : (0 : ℝ) < 3/2))
  · change x*u = (2 * ((2 : ℕ) : completionAt D.Kt v))⁻¹ * padicLog (1+c)
    rw [he, Nat.cast_ofNat, show y = 2*2*x from rfl, mul_assoc (2*2), inv_mul_cancel_left₀ h22]

/-- The entire global fractional ideal generated by b/2 maps into each
dyadic shell. The local multiplier may be any integral element. -/
theorem dyadic_ideal :
    ∃ a : D.Kt, a ≠ 0 ∧ ∀ v : FinitePlace D.Kt, residueChar v = twoPrime →
      let x := algebraMap D.Kt (completionAt D.Kt v) a
      ordp D.Kt v x = -(1/2) ∧
      ∀ u : completionAt D.Kt v, ‖u‖ ≤ 1 → x*u ∈ Iut.logShell (completionAt D.Kt v) 2 := by
  obtain ⟨a,ha,h⟩ := all_shells D
  refine ⟨a,ha,?_⟩
  intro v hv
  have h2 : ordp D.Kt v 2 = 1 := by
    have h := ordp_residueChar v
    rw [hv] at h
    simpa [twoPrime] using h
  have ho := (h v twoPrime hv).1
  rw [h2] at ho
  exact ⟨ho, (h v twoPrime hv).2⟩

theorem radius_two (v : FinitePlace D.Kt) (hv : residueChar v = twoPrime) :
    1/2 ≤ LocalConstruct.logShellRadius v twoPrime := by
  obtain ⟨a,ha,h⟩ := dyadic_ideal D
  have hm := (h v hv).2 1 (by simp)
  rw [mul_one] at hm
  have hn := (map_ne_zero_iff (algebraMap D.Kt (completionAt D.Kt v))
    (algebraMap D.Kt (completionAt D.Kt v)).injective).mpr ha
  have hr := radius_ge_mem hv hm hn
  rw [(h v hv).1, neg_neg] at hr
  exact hr
end Local

theorem dyadic_good (w : EE.loc D twoPrime) :
    ¬ IsBadK D (sectPlace D.placeSect w) := by
  rintro ⟨u,hu,hwu⟩
  have hr := residueChar_sectPlace D.placeSect w
  rw [residueChar_eq_of_liesOver hwu] at hr
  have ho := D.global.bad_odd u hu
  rw [hr] at ho
  exact (Nat.not_odd_iff_even.mpr even_two) ho

theorem dyadic_zero : massAt D dyadic = 0 := by
  classical
  rw [dyadic,massAt]
  exact Finset.sum_eq_zero fun w _ => by rw [if_neg (dyadic_good D w),mul_zero]

theorem packet_two (i : Fin (nC D)) :
    ((i.val+2 : ℕ) : ℝ) * (1/2) * Real.log 2 ≤ hullPacket D i dyadic := by
  rw [dyadic,finite_packet]
  have hl : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  let z : ℝ := ((i.val+2 : ℕ) : ℝ) * (1/2) * Real.log 2
  calc
    z = (∑ w, weight D.Fmod (.finite twoPrime) w) * z := by rw [weight_sum_one,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (weight_pos _ _ _).le
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (radius_two D _ (residueChar_sectPlace D.placeSect w))
        (Nat.cast_nonneg (i.val+2))) hl
      simpa [z,twoPrime] using h

theorem mass_support : (Function.support (massAt D)).Finite := by
  let i : Fin (nC D) := ⟨0,nC_pos D⟩
  refine (finite_support_hullPacket D i).subset ?_
  intro t ht
  have hm : 0 < massAt D t := lt_of_le_of_ne (massAt_nonneg D t) (Ne.symm ht)
  have hc : 0 < (((i.val+2 : ℕ) : ℝ) * (2/5)) := by positivity
  exact (lt_of_lt_of_le (mul_pos hc hm) (packet_lower D i t)).ne'

theorem packet_with_two (i : Fin (nC D)) :
    (((i.val+2 : ℕ) : ℝ) * (2/5)) * (mass D + (5/4)*Real.log 2) ≤
      ∑ᶠ t, hullPacket D i t := by
  classical
  let d : RationalPlace → ℝ := fun t => if t = dyadic then (5/4)*Real.log 2 else 0
  have hd : (Function.support d).Finite := by
    refine (Set.finite_singleton dyadic).subset ?_
    intro t ht
    by_contra h
    exact ht (if_neg h)
  have hs : ∑ᶠ t, d t = (5/4)*Real.log 2 := by
    rw [finsum_eq_single _ dyadic (fun t ht => if_neg ht)]
    exact if_pos rfl
  rw [mass, ← hs, ← finsum_add_distrib (mass_support D) hd, mul_finsum]
  refine finsum_le_finsum' ?_ (finite_support_hullPacket D i) ?_
  · refine ((mass_support D).union hd).subset ?_
    intro t ht
    by_contra hn
    have hm : massAt D t = 0 := by
      by_contra h
      exact hn (Or.inl h)
    have hd0 : d t = 0 := by
      by_contra h
      exact hn (Or.inr h)
    apply ht
    dsimp only
    rw [hm,hd0,add_zero,mul_zero]
  · intro t
    dsimp only
    by_cases ht : t = dyadic
    · subst t
      rw [dyadic_zero,zero_add,show d dyadic = (5/4)*Real.log 2 from if_pos rfl]
      refine le_trans ?_ (packet_two D i)
      exact le_of_eq (by ring)
    · rw [show d t = 0 from if_neg ht,add_zero]
      exact packet_lower D i t

/-- A uniform positive addition to the contribution from all selected bad places. -/
theorem global_volume_with_two :
    (((nC D : ℝ) + 3) / 5) * mass D + (((nC D : ℝ) + 3) / 4) * Real.log 2 ≤
      logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq,le_div_iff₀ (by exact_mod_cast nC_pos D)]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => packet_with_two D i)
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun j => (((j+2 : ℕ) : ℝ) * (2/5))) (nC D),sum_labels]
  exact le_of_eq (by ring)

theorem variant_with_two
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
      (((nC D : ℝ) + 3) / 5) * mass D + (((nC D : ℝ) + 3) / 4) * Real.log 2 +
      EE.guaranteed D) :
    Corollary312Variant (concreteVariantData D) := by
  apply EE.variant_of_guarantee D
  linarith only [h,global_volume_with_two D]

end Iut.BlindA
end

#print axioms Iut.BlindA.global_half_order
#print axioms Iut.BlindA.all_shells
#print axioms Iut.BlindA.dyadic_ideal
#print axioms Iut.BlindA.radius_two
#print axioms Iut.BlindA.global_volume_with_two
#print axioms Iut.BlindA.variant_with_two
