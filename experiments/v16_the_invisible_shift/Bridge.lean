import Rigid
import A
import B
import Joint
noncomputable section
namespace Iut.Joint
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB
/-- Blocks are supplied by the experiment. Co-generation inside a block
forces its assigned level to be constant. The dual certificate fixes the assignment. -/
theorem assignment_rigid {F : Rigid.Shape} {m b : ℕ} (W : ℕ → ℕ → ℤ)
    (cert : ∀ r, r < m → F b r 0 = [] ∧ ∀ p, p < b →
      Rigid.Safe F b r p ∧ (F b r p ≠ [] → Rigid.Cheapest W m r (F b r p)))
    (level : ℕ → ℕ) (hd : Function.Injective level)
    (X : ℕ → ℕ → ℝ) (name : ℕ → ℕ → ℕ)
    (inside : ∀ p, p < b → ∀ r, r < m → name p r < m)
    (inj : ∀ p, p < b → ∀ r t, r < m → t < m → name p r = name p t → r = t)
    (anchor : ∀ r, r < m → ∀ p, p < b → F b r p = [] → name p r = r)
    (readout : ∀ p, p < b → ∀ r, r < m → Period (X p r) (level (name p r)))
    (co : ∀ r, r < m → ∀ p, p < b → ∀ q ∈ F b r p,
      ∃ E : InitialThetaData.{0}, Observed E (X p r) ∧ Observed E (X q r)) :
    ∀ p, p < b → ∀ r, r < m → name p r = r := by
  apply (Rigid.dual W cert).2 name inside inj anchor
  intro r hr p hp q hq
  have hqb := (((cert r hr).2 p hp).1.2.2 q hq).1
  obtain ⟨E,h1,h2⟩ := co r hr p hp q hq
  apply hd
  exact (unique_level (readout p hp r hr) (common E h1)).trans
    (unique_level (common E h2) (readout q hqb r hr))

variable (D : InitialThetaData.{0})
theorem common_rate (i j : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver (sectPlace D.placeSect w) v) :
    ((j.val : ℝ)+1)^2 * rootRate D i p w = ((i.val : ℝ)+1)^2 * rootRate D j p w := by
  rw [EE.rate_eq D i p w v hv h, EE.rate_eq D j p w v hv h]
  push_cast
  ring

/-- The two normalized rows have equal denominators, yet no single place
can produce the proposed rates at labels one and two. -/
theorem false_match :
    Period (2 * (3/5)) 5 ∧ Period (2 * (4/5)) 5 ∧
    ¬ ∃ (E : InitialThetaData.{0}) (p : Nat.Primes) (w : EE.loc E p)
      (v : FinitePlace E.F) (i j : Fin (nC E)),
      v ∈ badPlacesOver E.F E.E E.VBad ∧
      FinitePlace.LiesOver (sectPlace E.placeSect w) v ∧
      i.val = 0 ∧ j.val = 1 ∧ rootRate E i p w = 3/5 ∧ rootRate E j p w = 24/5 := by
  refine ⟨?_,?_,?_⟩
  · convert rational_period (L := 5) (a := 6) (by decide) (by decide) 0 using 1
    norm_num
  · convert rational_period (L := 5) (a := 8) (by decide) (by decide) 0 using 1
    norm_num
  · rintro ⟨E,p,w,v,i,j,hv,h,h0,h1,ha,hb⟩
    have he := common_rate E i j p w v hv h
    norm_num [h0,h1,ha,hb] at he

theorem finite_lower :
    (2/5) * (mass D + (5/4)*Real.log 2) ≤ finiteMass D := by
  classical
  let i : Fin (nC D) := ⟨0,nC_pos D⟩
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
  refine finsum_le_finsum' ?_ (finiteRow_support D) ?_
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
      have h := packet_two D i
      rw [packet_factor] at h
      change _ ≤ primeMean D twoPrime
      norm_num [i] at h
      linarith only [h]
    · rw [show d t = 0 from if_neg ht,add_zero]
      rcases t with p|_
      · have h := packet_lower D i (.finite p)
        rw [packet_factor] at h
        change _ ≤ primeMean D p
        norm_num [i] at h
        linarith only [h]
      · simp [massAt,finiteRow]

def jointBudget : ℝ := ((nC D : ℝ)+3)/5 * mass D +
  ((nC D : ℝ)+3)/4 * Real.log 2 + ((nC D : ℝ)+3)/2 * Real.log Real.pi

theorem joint_volume : jointBudget D ≤ logVol D (hullOf D (vcI D)) := by
  refine le_trans ?_ (volume_bounds D).1
  have h := mul_le_mul_of_nonneg_left (add_le_add_left (finite_lower D) (Real.log Real.pi))
    (show 0 ≤ meanLabels D by unfold meanLabels; positivity)
  unfold jointBudget
  unfold meanLabels at h ⊢
  linarith only [h]

theorem conditional312
    (h : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ jointBudget D + EE.guaranteed D) :
    Corollary312Variant (concreteVariantData D) := by
  apply EE.variant_of_guarantee D
  linarith only [joint_volume D,h]
end Iut.Joint
end
#print axioms Iut.Joint.period_from_lattice
#print axioms Iut.Joint.incompatible
#print axioms Iut.Joint.from_pairs
#print axioms Iut.Joint.assignment_rigid
#print axioms Iut.Joint.false_match
#print axioms Iut.Joint.joint_volume
#print axioms Iut.Joint.conditional312
