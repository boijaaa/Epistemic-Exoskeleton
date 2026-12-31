import Iut.WallEquiv.VcI
import Iut.Concrete.LocalEstimate
import Iut.Implication.Theorem110

/-!
The finite-prime hull matrix factors as a column of label counts times a
single row of expected log-radii.  We retain the full finite contribution
and bound the remaining archimedean average between two elementary constants.
-/

namespace Iut.BlindB

open NumberField Wall WallEquiv LocalTheory
open scoped Pointwise

noncomputable section

set_option maxHeartbeats 1600000

private lemma average {ι E : Type} [Fintype ι] [Fintype E] [inst : Fintype (ι → E)]
    (w : E → ℝ) (hw : ∑ v, w v = 1) (f : E → ℝ) :
    ∑ c : ι → E, (∏ j, w (c j)) * (∑ j, f (c j)) =
      Fintype.card ι * ∑ v, w v * f v := by
  classical
  rw [Subsingleton.elim inst Pi.instFintype]
  clear inst
  exact sum_prod_tuple_mul_sum w hw f

variable (D : InitialThetaData.{0})

/-- Contribution per label at the rational prime p. -/
def primeMean (p : Nat.Primes) : ℝ :=
  ∑ v : LocalTheory.Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
    (LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p)

/-- Every finite packet is determined by a single mean, including at wild primes. -/
theorem packet_factor (i : Fin (nC D)) (p : Nat.Primes) :
    hullPacket D i (.finite p) = ((i.val : ℝ) + 2) * primeMean D p := by
  rw [hullPacket_finite]
  let f : LocalTheory.Fiber D.Fmod (.finite p) → ℝ := fun v =>
    LocalConstruct.logShellRadius (sectPlace D.placeSect v) p * Real.log p
  calc
    _ = ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p),
        (∏ j, weight D.Fmod (.finite p) (c j)) * (∑ j, f (c j)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      refine congrArg (tupleWeight (.finite p) c * ·) (Finset.sum_congr rfl fun j _ => ?_)
      rw [tuple_finite D.placeSect c j] <;> rfl
    _ = _ := by
      rw [average _ (weight_sum_one D.Fmod (.finite p)) f, card_labelType]
      push_cast <;> rfl

/-- All two-by-two minors vanish, even for distinct residue characteristics. -/
theorem packet_minor (i j : Fin (nC D)) (p r : Nat.Primes) :
    hullPacket D i (.finite p) * hullPacket D j (.finite r) =
    hullPacket D i (.finite r) * hullPacket D j (.finite p) := by
  simp only [packet_factor]
  ring

open LocalConstruct PadicLogVolume in
private lemma radius_nonneg {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} {w : FinitePlace K} (hw : residueChar w = p) :
    0 ≤ logShellRadius w p := by
  obtain ⟨y, _, _, hmax, heq⟩ := exists_isGreatest_logShellRadius (p := p) hw
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have h1 : (1 : completionAt K w) ∈ Iut.logShell (completionAt K w) p :=
    closedBall_subset_logShell p.2 (norm_natCast_lt_one_completion hw) (by simp)
  have hy : 1 ≤ ‖y‖ := by simpa using hmax 1 h1
  rw [heq, ordp]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.log_nonneg hy))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (residueChar_prime w).one_lt.le))))

theorem primeMean_nonneg (p : Nat.Primes) : 0 ≤ primeMean D p := by
  refine Finset.sum_nonneg fun v _ => mul_nonneg (weight_pos _ _ _).le ?_
  exact mul_nonneg (radius_nonneg (p := p) (residueChar_sectPlace D.placeSect v))
    (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))

/-- The coefficient at infinity is set to zero to isolate the finite contribution. -/
def finiteRow : RationalPlace → ℝ
  | .finite p => primeMean D p
  | .infinite => 0

theorem finiteRow_support : (Function.support (finiteRow D)).Finite := by
  let i : Fin (nC D) := ⟨0, nC_pos D⟩
  refine (finite_support_hullPacket D i).subset ?_
  intro v h
  rcases v with p | _
  · change hullPacket D i (.finite p) ≠ 0
    rw [packet_factor]
    exact mul_ne_zero (by positivity) h
  · exact (h rfl).elim

def finiteMass : ℝ := ∑ᶠ v, finiteRow D v

theorem finiteMass_nonneg : 0 ≤ finiteMass D := by
  refine finsum_nonneg fun v => ?_
  rcases v with p | _
  · exact primeMean_nonneg D p
  · exact le_rfl

/-- Exact common finite coefficient for each capsule, with the archimedean value separated. -/
theorem capsule_split (i : Fin (nC D)) :
    (∑ᶠ v, hullPacket D i v) =
      ((i.val : ℝ) + 2) * finiteMass D + hullPacket D i .infinite := by
  have key : hullPacket D i = fun v => ((i.val : ℝ) + 2) * finiteRow D v +
      if v = .infinite then hullPacket D i .infinite else 0 := by
    funext v
    rcases v with p | _
    · simp [finiteRow, packet_factor]
    · simp [finiteRow]
  have hs : (Function.support (fun v => ((i.val : ℝ) + 2) * finiteRow D v)).Finite := by
    refine (finiteRow_support D).subset fun v hv => ?_
    change finiteRow D v ≠ 0
    intro hz
    exact hv (by rw [hz, mul_zero])
  have hi : (Function.support (fun v : RationalPlace =>
      if v = .infinite then hullPacket D i .infinite else 0)).Finite :=
    (Set.finite_singleton RationalPlace.infinite).subset fun v hv => by
      by_contra h
      exact hv (if_neg h)
  conv_lhs => rw [key]
  rw [finsum_add_distrib hs hi, ← mul_finsum,
    finsum_eq_single _ RationalPlace.infinite fun x hx => if_neg hx, if_pos rfl] <;> rfl

/-- Mean number of labels in a capsule. -/
def meanLabels : ℝ := ((nC D : ℝ) + 3) / 2

private lemma label_sum (x : ℝ) :
    (∑ i : Fin (nC D), ((i.val : ℝ) + 2) * x) / nC D = meanLabels D * x := by
  have h := sum_affine_quadratic (nC D) x 0 0
  simp only [zero_mul, add_zero] at h
  have hn : (nC D : ℝ) ≠ 0 := by exact_mod_cast (nC_pos D).ne'
  simp_rw [mul_comm _ x]
  rw [h, meanLabels]
  field_simp
  <;> ring

def archMean : ℝ := (∑ i : Fin (nC D), hullPacket D i .infinite) / nC D

theorem volume_split :
    logVol D (hullOf D (vcI D)) = meanLabels D * finiteMass D + archMean D := by
  rw [logVol_hull_vcI_eq]
  simp_rw [capsule_split]
  rw [Finset.sum_add_distrib, add_div, label_sum] <;> rfl

/-- Residual scalar inequality after eliminating all finite tuples and capsules. -/
theorem variant_iff :
    Corollary312Variant (concreteVariantData D) ↔
    (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
      meanLabels D * finiteMass D + archMean D + gap D := by
  rw [variant_iff_le_rhs, gap_eq_rhs_add, volume_split]
  constructor <;> intro h <;> linarith only [h]

/-- The endpoint in the real line generated by the tensor unit belongs to the ball.
Every polydisc containing that point must contain the entire smaller polydisc. -/
private theorem arch_lower {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (c : ι → Place K) :
    Fintype.card ι * Real.log Real.pi ≤
      LocalConstruct.componentVol .infinite c
        (leastHull .infinite c (LocalConstruct.archLogShell c)) := by
  let t := Real.pi ^ Fintype.card ι
  have ht : 0 < t := pow_pos Real.pi_pos _
  have hunit : LocalConstruct.archTensorInner c 1 1 = 1 := by
    have h := LocalConstruct.archTensorInner_self_tprod c 1
    simp only [Pi.one_apply, LocalConstruct.archAbs_one, Finset.prod_const_one, one_pow] at h
    exact h
  have hmem : algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t ∈
      LocalConstruct.archLogShell c := by
    have hs : algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t =
        t • (1 : LocalConstruct.Tensor K .infinite c) := by
      rw [Algebra.smul_def, mul_one]
    rw [hs, LocalConstruct.mem_archLogShell]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hunit, mul_one]
    exact le_of_eq (pow_two t).symm
  obtain ⟨a, ha, hsub, heq⟩ := exists_leastHull_eq (LocalConstruct.archLogShell_admissible c)
  have hsmall : algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t •
      LocalConstruct.archIntegral c ⊆ a • LocalConstruct.archIntegral c := by
    intro x hx
    refine (LocalConstruct.mem_smul_archIntegral_iff ha).mpr fun m => ?_
    refine ((LocalConstruct.mem_algebraMap_smul_archIntegral ht).mp hx m).trans ?_
    have h := (LocalConstruct.mem_smul_archIntegral_iff ha).mp (hsub hmem) m
    rwa [LocalConstruct.norm_archChar_algebraMap, abs_of_pos ht] at h
  rw [heq, ← Real.log_pow]
  have hu : IsUnit (algebraMap ℝ (LocalConstruct.Tensor K .infinite c) t) :=
    (isUnit_iff_ne_zero.mpr ht.ne').map _
  change Real.log t ≤ _
  rw [← LocalConstruct.componentVol_arch_scale (c := c) t ht]
  exact LocalConstruct.componentVol_mono (vQ := .infinite) (c := c) _ a hu ha hsmall

/-- The common label count controls the archimedean term on both sides. -/
theorem packet_arch_bounds (i : Fin (nC D)) :
    ((i.val : ℝ) + 2) * Real.log Real.pi ≤ hullPacket D i .infinite ∧
    hullPacket D i .infinite ≤ ((i.val : ℝ) + 2) * Real.log (Real.sqrt 2 * Real.pi) := by
  have hconst (x : ℝ) :
      (∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod .infinite,
        tupleWeight .infinite c * (Fintype.card (InitialThetaData.Lab (nC D) i) * x)) =
      ((i.val : ℝ) + 2) * x := by
    rw [← Finset.sum_mul, sum_tupleWeight D.placeSect (nC D) i .infinite,
      one_mul, card_labelType]
    push_cast
    <;> rfl
  constructor
  · rw [← hconst, hullPacket]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    exact arch_lower (tuple D.placeSect .infinite c)
  · rw [← hconst, hullPacket]
    refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    exact (LocalConstruct.componentVol_archLogShell_le_leastHull_le
      (tuple D.placeSect .infinite c)).2

theorem arch_bounds :
    meanLabels D * Real.log Real.pi ≤ archMean D ∧
      archMean D ≤ meanLabels D * Real.log (Real.sqrt 2 * Real.pi) := by
  rw [← label_sum D, ← label_sum D, archMean]
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (packet_arch_bounds D i).1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (packet_arch_bounds D i).2) (Nat.cast_nonneg _)⟩

theorem volume_bounds :
    meanLabels D * (finiteMass D + Real.log Real.pi) ≤ logVol D (hullOf D (vcI D)) ∧
      logVol D (hullOf D (vcI D)) ≤
        meanLabels D * (finiteMass D + Real.log (Real.sqrt 2 * Real.pi)) := by
  rw [volume_split, mul_add, mul_add]
  exact ⟨add_le_add le_rfl (arch_bounds D).1, add_le_add le_rfl (arch_bounds D).2⟩

/-- The arithmetic condition here contains only one-place means and the pilot degree. -/
theorem variant_of_mass (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
    meanLabels D * (finiteMass D + Real.log Real.pi)) :
    Corollary312Variant (concreteVariantData D) :=
  variant_of_ss D (h.trans (volume_bounds D).1)

/-- An explicit case with no assumptions on ramification, number of bad places or the gap. -/
theorem variant_of_small_pilot (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
    meanLabels D * Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) := by
  apply variant_of_mass
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (finiteMass_nonneg D)) (by unfold meanLabels; positivity))

/-- A sufficient condition directly on the unscaled q-divisor, uniform in ℓ.
The factor six comes from the ratio of the quadratic and linear label sums. -/
theorem variant_of_logQ_le_six (h : D.qPilot.logQ ≤
    6 * (finiteMass D + Real.log Real.pi)) :
    Corollary312Variant (concreteVariantData D) := by
  have hell : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hN : 2 * (nC D : ℝ) + 1 ≤ D.ℓ := by
    have h5 : 5 ≤ D.ℓ := D.prime.five_le
    exact_mod_cast (show 2 * nC D + 1 ≤ D.ℓ by unfold nC; omega)
  have hf : (sFactor (nC D) - 1) * 6 ≤ meanLabels D * (2 * D.ℓ) := by
    rw [sFactor_eq (nC_pos D), meanLabels]
    nlinarith [mul_le_mul_of_nonneg_left hN
      (show (0 : ℝ) ≤ (nC D : ℝ) + 1 by positivity)]
  have hx : 0 ≤ finiteMass D + Real.log Real.pi :=
    add_nonneg (finiteMass_nonneg D) (Real.log_nonneg (by linarith [Real.pi_gt_three]))
  apply variant_of_mass
  rw [QPilotData.absLogQ, ← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * D.ℓ)]
  calc
    _ ≤ (sFactor (nC D) - 1) * (6 * (finiteMass D + Real.log Real.pi)) :=
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr D.one_lt_wallS.le)
    _ = (sFactor (nC D) - 1) * 6 * (finiteMass D + Real.log Real.pi) := by ring
    _ ≤ meanLabels D * (2 * D.ℓ) * (finiteMass D + Real.log Real.pi) :=
      mul_le_mul_of_nonneg_right hf hx
    _ = _ := by ring

theorem variant_of_logQ_le_six_log_pi (h : D.qPilot.logQ ≤ 6 * Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) :=
  variant_of_logQ_le_six D (h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (finiteMass_nonneg D)) (by norm_num)))

end
end Iut.BlindB
