/- Lean 4.32.0, LANA 684d7466511692c69f7c5fe4e5a206d55c694320, with NormGrid.
   The class of allowed completions is part of every minimality statement. -/
import NormGrid
import Iut.Concrete.Literal

/- Extract of the previously checked ThetaVolume.lean, Sparse21.
   Retains the integer minimum construction. Namespaced here to avoid collisions. -/
noncomputable section
namespace Iut.CarryMinimum
open NumberField Wall WallEquiv LocalTheory Origin
open scoped Classical Pointwise
variable (D : InitialThetaData.{0})
def lit := D.thetaPilotOn (nC D) (InitialThetaData.litLabels _)
    (InitialThetaData.litLabels_nonempty _)

variable (i : Fin (nC D)) (p : Nat.Primes)
abbrev Lab := InitialThetaData.Lab (nC D) i

def packet (t : RationalPlace) :=
  (vol D.placeSect (nC D)).packetVol i t ((hullOf D (lit D) i).region t)

lemma proj_lit (t : RationalPlace)
    (c : Lab D i → Fiber D.Fmod t) :
    LocalTheory.proj D.placeSect t c ((hullOf D (lit D) i).region t) =
      leastHull t (LocalTheory.tuple D.placeSect t c)
        (D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) t c) :=
  proj_hull_productRegion D.placeSect (nC D) i t _
    (fun c => D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i) t c) c

variable (c : Lab D i → EE.loc D p)
def litVol := componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
  (leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
    (D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) (.finite p) c))

def baseVol := componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
  (leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
    (shell D.Kt p (LocalTheory.tuple D.placeSect _ c)))

lemma scale_vol {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {C : ι → Place K} (hc : ∀ j, LocalConstruct.IsOver K p (C j)) (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w) (hx : x ≠ 0) :
    componentVol K (.finite p) C (incl K p C l w hw x • leastHull (.finite p) C (shell K p C)) =
    componentVol K (.finite p) C (leastHull (.finite p) C (shell K p C)) -
      ordp K w x * Real.log p := by
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  exact LocalConstruct.vol_shift hc l x hx

lemma arch_packet : hullPacket D i .infinite = packet D i .infinite := by
  unfold hullPacket packet
  rw [LocalTheory.packetVol_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [proj_lit]
  have he : D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) .infinite c =
      D.thetaComponent (nC D) i .infinite c := rfl
  rw [he, thetaComponent_infinite]
  rfl

lemma packet_support : Function.HasFiniteSupport (packet D i) :=
  (vol D.placeSect (nC D)).finite_support_packetVol (hullOf D (lit D) i)

section Orbit
variable {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {C : ι → Place K} (hc : ∀ j, LocalConstruct.IsOver K p (C j))

include hc in
lemma orbit_subset (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w)
    (m : ℤ) (hfit : LocalConstruct.fits p w x m) :
    (⋃ φ ∈ indAut K (.finite p) C, φ '' (incl K p C l w hw x • shell K p C)) ⊆
      (LocalConstruct.primeUnit p C ^ m : (LocalTheory.Tensor K (.finite p) C)ˣ).val •
        leastHull (.finite p) C (shell K p C) := by
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  let t := ((p : ℕ) : ℚ_[p]) ^ m
  have he : (LocalConstruct.primeUnit p C ^ m : (LocalTheory.Tensor K (.finite p) C)ˣ).val =
      algebraMap ℚ_[p] (LocalTheory.Tensor K (.finite p) C) t := by
    rw [← LocalConstruct.incl_natCast_prime_zpow (p:=p) (c:=C) l _ (LocalConstruct.hW hc l),
      ← LocalConstruct.incl_padicEmb hc l t]
    simp only [t, map_zpow₀, map_natCast]
  rw [he]
  refine Set.iUnion₂_subset fun φ hφ => ?_
  have him := Set.image_mono (f:=φ) (LocalConstruct.fit_subset hc l x m hfit)
  rw [LocalConstruct.image_smul_tensorLogShell
    (LocalConstruct.tensorAut_subset_latticeAut p C hφ)] at him
  intro z hz
  obtain ⟨r,hr,rfl⟩ := him hz
  refine ⟨r, subset_leastHull (shell_admissible p C) hr, ?_⟩
  exact (Algebra.smul_def t r).symm

include hc in
lemma orbit_hull (l : ι)
    (w : FinitePlace K) (hw : C l = Place.finite w) (x : completionAt K w)
    (m : ℤ) (hfit : LocalConstruct.fits p w x m)
    (hmax : ∀ n, LocalConstruct.fits p w x n → n ≤ m) :
    leastHull (.finite p) C
      (⋃ φ ∈ indAut K (.finite p) C, φ '' (incl K p C l w hw x • shell K p C)) =
      (LocalConstruct.primeUnit p C ^ m : (LocalTheory.Tensor K (.finite p) C)ˣ).val •
        leastHull (.finite p) C (shell K p C) := by
  rw [← LocalConstruct.incl_natCast_prime_zpow (p:=p) (c:=C) l w hw]
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  exact LocalConstruct.exact_hull hc l x m hfit hmax
end Orbit

/-- When label L achieves the smallest integer depth, its orbit already
    supplies the whole literal hull. -/
theorem minimum_hull (L : Lab D i)
    (hL : ∀ l, rootDepth D i p (c L) ≤ rootDepth D i p (c l)) :
    leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (D.thetaComponentOn (nC D) i (InitialThetaData.litLabels _ i) (.finite p) c) =
      (LocalConstruct.primeUnit p (LocalTheory.tuple D.placeSect _ c) ^
        rootDepth D i p (c L)).val •
        leastHull (.finite p) (LocalTheory.tuple D.placeSect _ c)
          (shell D.Kt p (LocalTheory.tuple D.placeSect _ c)) := by
  let C := LocalTheory.tuple D.placeSect (.finite p) c
  let m := rootDepth D i p (c L)
  have hc := tuple_isOver D.placeSect p c
  let x := fun l => D.qroot (sectPlace D.placeSect (c l)) ^ (i.val+1)^2
  have hθ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i)
    (.finite p) c
  apply Set.Subset.antisymm
  · obtain ⟨a,ha,_,he⟩ := exists_leastHull_eq (shell_admissible p C)
    rw [he, smul_smul]
    refine leastHull_subset ((LocalConstruct.primeUnit p C ^ m).isUnit.mul ha) ?_
    rw [← smul_smul, ← he]
    intro z hz
    obtain ⟨φ,hφ,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨l,_,hl⟩ := Set.mem_iUnion₂.mp hy
    exact orbit_subset p hc l _ (tuple_finite D.placeSect c l) (x l) m
      ((EE.fits_iff D i p (c l) m).mpr (hL l)) (Set.mem_iUnion₂.mpr ⟨φ,hφ,y,hl,rfl⟩)
  · have hs := (rootDepth_exists D i p (c L)).choose_spec
    rw [← orbit_hull p hc L _ (tuple_finite D.placeSect c L) (x L) m hs.1 hs.2]
    apply leastHull_mono _ hθ
    refine Set.iUnion₂_subset fun φ hφ => ?_
    exact Set.subset_iUnion₂_of_subset φ hφ
      (Set.image_mono (Set.subset_iUnion₂_of_subset L (Set.mem_univ _) (Set.Subset.refl _)))

theorem minimum_loss (L : Lab D i)
    (hL : ∀ l, rootDepth D i p (c L) ≤ rootDepth D i p (c l)) :
    baseVol D i p c - litVol D i p c =
      (rootDepth D i p (c L) : ℝ) * Real.log p := by
  let w := sectPlace D.placeSect (c L)
  let m := rootDepth D i p (c L)
  have hp : ordp D.Kt w (((p : ℕ) : completionAt D.Kt w)^m) = m := by
    rw [← residueChar_sectPlace D.placeSect (c L), LocalConstruct.ordp_zpow_residueChar]
  have he := scale_vol p (tuple_isOver D.placeSect p c) L w (tuple_finite D.placeSect c L)
    (((p : ℕ) : completionAt D.Kt w)^m) (zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))
  rw [hp] at he
  unfold litVol baseVol
  rw [minimum_hull D i p c L hL, ← LocalConstruct.incl_natCast_prime_zpow
    (p:=p) (c:=LocalTheory.tuple D.placeSect (.finite p) c) L w (tuple_finite D.placeSect c L)]
  rw [he]
  ring


/-- The label set is nonempty, so the minimum is attained in every tuple. -/
lemma exists_lowest : ∃ L : Lab D i, ∀ l, rootDepth D i p (c L) ≤ rootDepth D i p (c l) := by
  obtain ⟨L,_,hL⟩ := Finset.exists_min_image (Finset.univ : Finset (Lab D i))
    (fun l => rootDepth D i p (c l)) ⟨InitialThetaData.distinguished _ i, Finset.mem_univ _⟩
  exact ⟨L, fun l => hL l (Finset.mem_univ _)⟩

def lowest : ℤ := rootDepth D i p (c (exists_lowest D i p c).choose)

theorem lowest_le (l : Lab D i) : lowest D i p c ≤ rootDepth D i p (c l) :=
  (exists_lowest D i p c).choose_spec l

def minimumAt : RationalPlace → ℝ
  | .finite p => ∑ c : Lab D i → EE.loc D p,
      tupleWeight (.finite p) c * ((lowest D i p c : ℝ) * Real.log p)
  | .infinite => 0

def meanMinimum : ℝ := (∑ i : Fin (nC D), ∑ᶠ t, minimumAt D i t) / nC D

theorem minimum_packet (t : RationalPlace) :
    hullPacket D i t - packet D i t = minimumAt D i t := by
  rcases t with p|_
  · unfold hullPacket packet
    rw [LocalTheory.packetVol_eq, ← Finset.sum_sub_distrib, minimumAt]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, proj_lit]
    exact congrArg (tupleWeight (.finite p) c * ·)
      (minimum_loss D i p c _ (exists_lowest D i p c).choose_spec)
  · simp [arch_packet, minimumAt]

/-- An exact formula, with no sparsity or sign hypotheses. -/
theorem literal_exact :
    (concreteVariantDataLit D).rhsData.rhs =
      logVol D (hullOf D (vcI D)) - meanMinimum D := by
  rw [logVol_hull_vcI_eq, meanMinimum, ← sub_div, ← Finset.sum_sub_distrib]
  change (∑ i : Fin (nC D), ∑ᶠ t, packet D i t) / (nC D : ℝ) = _
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← finsum_sub_distrib (finite_support_hullPacket D k) (packet_support D k)]
  exact finsum_congr fun t => (minimum_packet D k t).symm

theorem literal_iff_minimum :
    Corollary312Variant (concreteVariantDataLit D) ↔
    meanMinimum D ≤ logVol D (hullOf D (vcI D)) + D.qPilot.absLogQ := by
  change -D.qPilot.absLogQ ≤ (concreteVariantDataLit D).rhsData.rhs ↔ _
  rw [literal_exact]
  constructor <;> intro h <;> linarith only [h]

/-- With homogeneous depths within each fibre, a permutation of labels
    cannot supply the lost volume. -/
theorem homogeneous_depth
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes) (u v : EE.loc D p),
      rootDepth D i p u = rootDepth D i p v) :
    meanMinimum D = meanDepth D := by
  unfold meanMinimum meanDepth
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => finsum_congr fun t => ?_) rfl
  rcases t with p|_
  · let l := InitialThetaData.distinguished (nC D) i
    have he : ∀ c : Lab D i → EE.loc D p, lowest D i p c = rootDepth D i p (c l) :=
      fun c => h i p _ _
    rw [minimumAt,depthAt]
    simp_rw [he]
    exact sum_prod_tuple_mul_coord (weight D.Fmod (.finite p)) (weight_sum_one D.Fmod _)
      (fun w => (rootDepth D i p w : ℝ) * Real.log p) l
  · rfl

theorem literal_iff_variant_of_homogeneous
    (h : ∀ (i : Fin (nC D)) (p : Nat.Primes) (u v : EE.loc D p),
      rootDepth D i p u = rootDepth D i p v) :
    Corollary312Variant (concreteVariantDataLit D) ↔
    Corollary312Variant (concreteVariantData D) := by
  rw [literal_iff_minimum, variant_iff_depth, homogeneous_depth D h]
/-- The exact gain from allowing all label positions in the literal reading. -/
theorem label_gain :
    (concreteVariantDataLit D).rhsData.rhs - (concreteVariantData D).rhsData.rhs =
      meanDepth D - meanMinimum D := by
  rw [literal_exact, rhs_eq_container_sub_meanDepth]
  ring

theorem no_gain_of_single_fibres (h : ∀ p, Subsingleton (EE.loc D p)) :
    (concreteVariantDataLit D).rhsData.rhs = (concreteVariantData D).rhsData.rhs := by
  apply sub_eq_zero.mp
  rw [label_gain, homogeneous_depth D (fun i p u v => congrArg (rootDepth D i p)
    ((h p).elim u v)), sub_self]
end Iut.CarryMinimum
end

noncomputable section
namespace Iut.CarryBridge
open Wall WallEquiv WallEquiv.NonDerivable
open scoped Classical

section Packages
variable (P : Thm311Package)
def base : ℝ := P.V - P.s * P.a
def shortfall : ℝ := max 0 (-P.a - base P)
def passes : Prop := -P.a ≤ P.R

/-- The full output predicate, together with volume, already decides the variant. -/
theorem same_volume_iff :
    (∃ U, P.Adelic U ∧ P.InHull U ∧ P.vol U = P.vol P.qRegion) ↔ passes P := by
  rw [P.vol_qRegion]
  constructor
  · rintro ⟨U,hU,hH,he⟩
    exact he.ge.trans (P.hull_le U hU hH)
  · exact P.hull_exists _

theorem strong_iff : P.Xi ↔ shortfall P = 0 := by
  rw [P.xi_iff, Thm311Package.SS, shortfall, base, max_eq_left_iff]
  constructor <;> intro h <;> linarith only [h]

/-- Keep all operations and the literal ceiling. Only the chosen hull and R are replaced.
    There is no assertion that this construction comes from an elliptic curve. -/
def changeHull (r : ℝ) (lo : base P ≤ r) (hi : r ≤ P.Rlit) : Thm311Package :=
  { P with
    R := r
    InHull := fun U => P.vol U ≤ r
    hull_le := fun _ _ h => h
    hull_exists := by
      intro x hx
      have he : P.vol (P.archScale (Real.exp x) P.integral) = x := by
        rw [P.vol_archScale _ (Real.exp_pos _) _ P.adelic_integral,
          P.vol_integral, Real.log_exp, zero_add]
      exact ⟨_, P.adelic_archScale _ (Real.exp_pos x) _ P.adelic_integral, he.le.trans hx, he⟩
    lgp_inHull := by
      intro S h hs
      rw [P.vol_lgp S h]
      change -(P.s * P.a) + P.vol S ≤ r
      unfold base at lo
      linarith only [lo, P.ind3_le S h hs]
    R_le_Rlit := hi }

/-- Data visible to this observer. The full output predicate is deliberately hidden. -/
def agrees (Q : Thm311Package) : Prop :=
  Q.ell = P.ell ∧ Q.logQ = P.logQ ∧ Q.a = P.a ∧ Q.V = P.V ∧ Q.Rlit = P.Rlit

theorem agrees_change (r lo hi) : agrees P (changeHull P r lo hi) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem agrees_base {Q : Thm311Package} (h : agrees P Q) : base Q = base P := by
  unfold base Thm311Package.s Thm311Package.ellStar
  rw [h.1,h.2.2.1,h.2.2.2.1]

/-- An exact test for ambiguity, even if the larger ceiling is observed. -/
theorem splits_iff :
    (∃ L H, agrees P L ∧ agrees P H ∧ ¬ passes L ∧ passes H) ↔
    base P < -P.a ∧ -P.a ≤ P.Rlit := by
  constructor
  · rintro ⟨L,H,hL,hH,hl,hh⟩
    unfold passes at hl hh
    constructor
    · rw [← agrees_base P hL, ← hL.2.2.1]
      exact lt_of_le_of_lt L.V_sub_le_R (not_le.mp hl)
    · rw [← hH.2.2.1, ← hH.2.2.2.2]
      exact hh.trans H.R_le_Rlit
  · rintro ⟨hlt,hle⟩
    exact ⟨_,_,agrees_change P _ le_rfl (hlt.le.trans hle),
      agrees_change P _ hlt.le hle, not_le.mpr hlt, le_rfl⟩

/-- Least *consistent* lower bound on the unobserved gap forcing the variant. -/
theorem least_bound (g : ℝ) (hg : 0 ≤ g) (fit : base P + g ≤ P.Rlit) :
    (∀ Q, agrees P Q → base Q + g ≤ Q.R → passes Q) ↔ shortfall P ≤ g := by
  rw [shortfall, max_le_iff, and_iff_right hg]
  constructor
  · intro h
    have hh : -P.a ≤ base P + g := h _ (agrees_change P _ (le_add_of_nonneg_right hg) fit) le_rfl
    linarith only [hh]
  · intro h Q hQ hr
    unfold passes
    rw [hQ.2.2.1]
    rw [agrees_base P hQ] at hr
    linarith only [hr,h]

/-- An explicit pair. Both fail the stronger step in this model. -/
theorem pair_seven :
    ∃ L H, agrees counterexample L ∧ agrees counterexample H ∧
    L.R = -(11/3 : ℝ) ∧ H.R = -1 ∧ ¬ L.Xi ∧ ¬ H.Xi ∧ ¬ passes L ∧ passes H := by
  let P := counterexample
  have ha : P.a = 1 := by change (14 : ℝ) / (2 * (7 : ℕ)) = 1; norm_num
  have hb : base P = -(11/3 : ℝ) := by
    unfold base
    rw [ha]
    change 1 - sFactor ((7 - 1) / 2) * 1 = -(11/3 : ℝ)
    rw [sFactor_eq (by decide)]
    norm_num
  have hu : P.Rlit = 1 := rfl
  have hn (Q : Thm311Package) (h : agrees P Q) : ¬ Q.Xi := by
    rw [strong_iff, shortfall, agrees_base P h, h.2.2.1, ha, hb]
    norm_num
  have low := agrees_change P (-(11/3 : ℝ)) hb.le (by rw [hu]; norm_num)
  have high := agrees_change P (-1) (by rw [hb]; norm_num) (by rw [hu]; norm_num)
  refine ⟨_,_,low,high,rfl,rfl,hn _ low,hn _ high,?_,?_⟩
  · change ¬ -P.a ≤ -(11/3 : ℝ)
    rw [ha]
    norm_num
  · change -P.a ≤ -1
    rw [ha]

/-- Conversely, fixing the entire variant hull does not fix a larger literal
    ceiling in the package. The field Rlit alone is changed. -/
def setLiteral (r : ℝ) (hr : P.R ≤ r) : Thm311Package :=
  { P with Rlit := r, R_le_Rlit := hr }

def litPass (Q : Thm311Package) : Prop := -Q.a ≤ Q.Rlit

theorem literal_splits_iff :
    (∃ (r t : ℝ) (hr : P.R ≤ r) (ht : P.R ≤ t),
      ¬ litPass (setLiteral P r hr) ∧ litPass (setLiteral P t ht)) ↔ P.R < -P.a := by
  constructor
  · rintro ⟨r,t,hr,ht,h,_⟩
    exact hr.trans_lt (not_le.mp (show ¬ -P.a ≤ r from h))
  · intro h
    exact ⟨P.R,-P.a,le_rfl,h.le,not_le.mpr h,le_rfl⟩

theorem literal_least (g : ℝ) (hg : 0 ≤ g) :
    (∀ (r : ℝ) (hr : P.R ≤ r), P.R + g ≤ r → litPass (setLiteral P r hr)) ↔
      max 0 (-P.a - P.R) ≤ g := by
  rw [max_le_iff, and_iff_right hg]
  constructor
  · intro h
    have ht : -P.a ≤ P.R + g := h (P.R + g) (le_add_of_nonneg_right hg) le_rfl
    linarith only [ht]
  · intro h r _ hr
    change -P.a ≤ r
    linarith only [h,hr]

end Packages

section Observations
variable {ι : Type} (T S : Finset ι) (x : ι → ℝ) (d : ℝ)

/-- Independent nonnegative completions, with the coordinates in S fixed. -/
def Cert : Prop :=
  ∀ y : ι → ℝ, (∀ i ∈ T, 0 ≤ y i) → (∀ i ∈ S, y i = x i) → d ≤ ∑ i ∈ T, y i

theorem cert_iff (hs : S ⊆ T) (hx : ∀ i ∈ T, 0 ≤ x i) :
    Cert T S x d ↔ d ≤ ∑ i ∈ S, x i := by
  classical
  constructor
  · intro h
    let z : ι → ℝ := fun i => if i ∈ S then x i else 0
    have hz : ∀ i ∈ T, 0 ≤ z i := by
      intro i hi
      unfold z
      split
      · exact hx i hi
      · exact le_rfl
    have he : ∀ i ∈ S, z i = x i := fun i hi => if_pos hi
    have eu : ∑ i ∈ S, z i = ∑ i ∈ T, z i :=
      Finset.sum_subset hs fun i _ hi => if_neg hi
    exact (h z hz he).trans_eq (eu.symm.trans (Finset.sum_congr rfl he))
  · intro h y hy he
    have he' : ∑ i ∈ S, y i = ∑ i ∈ S, x i := Finset.sum_congr rfl he
    rw [← he'] at h
    exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => hy i hi))

/-- When a site is omitted and d is positive, a yes/no pair with equal observations
    always exists somewhere in the relaxed class. -/
theorem omitted_pair {j : ι} (hj : j ∈ T) (hn : j ∉ S) (hd : 0 < d) :
    ∃ u v : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      (∀ i ∈ S, u i = v i) ∧ (∑ i ∈ T, u i) < d ∧ d ≤ ∑ i ∈ T, v i := by
  classical
  refine ⟨fun _ => 0, fun i => if j = i then d else 0, fun _ => le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : j = i <;> simp [h,hd.le]
  · intro i hi
    exact (if_neg (show j ≠ i from fun he => hn (he ▸ hi))).symm
  · simpa using hd
  · simp [hj]

/-- If the selected set is above a cut t and the rest below t,
    a smaller set loses at least t. Ties at the cut are allowed. -/
theorem smaller_loses (hs : S ⊆ T) (t : ℝ) (ht : 0 ≤ t)
    (top : ∀ i ∈ S, t ≤ x i) (rest : ∀ i ∈ T, i ∉ S → x i ≤ t)
    (B : Finset ι) (hb : B ⊆ T) (size : B.card < S.card) :
    (∑ i ∈ B, x i) ≤ (∑ i ∈ S, x i) - t := by
  let f := fun i => max (x i - t) 0
  have hB : (∑ i ∈ B, (x i - t)) ≤ ∑ i ∈ T, f i :=
    (Finset.sum_le_sum (s := B) (fun i _ => le_max_left (x i - t) 0)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hb (fun i _ _ => le_max_right _ _))
  have hS : (∑ i ∈ S, (x i - t)) = ∑ i ∈ T, f i := by
    have h : (∑ i ∈ S, f i) = ∑ i ∈ T, f i :=
      Finset.sum_subset hs fun i hi hn => max_eq_right (sub_nonpos.mpr (rest i hi hn))
    rw [← h]
    exact Finset.sum_congr rfl fun i hi => (max_eq_left (sub_nonneg.mpr (top i hi))).symm
  rw [← hS, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hB
  have hc : (B.card : ℝ) + 1 ≤ S.card := by exact_mod_cast (show B.card + 1 ≤ S.card from size)
  linarith only [hB, mul_le_mul_of_nonneg_right hc ht]

theorem minimum_certificate (hs : S ⊆ T) (hx : ∀ i ∈ T, 0 ≤ x i)
    (t : ℝ) (ht : 0 ≤ t) (top : ∀ i ∈ S, t ≤ x i)
    (rest : ∀ i ∈ T, i ∉ S → x i ≤ t)
    (pass : d ≤ ∑ i ∈ S, x i) (miss : (∑ i ∈ S, x i) - t < d) :
    Cert T S x d ∧ ∀ B ⊆ T, Cert T B x d → S.card ≤ B.card := by
  refine ⟨(cert_iff T S x d hs hx).mpr pass, ?_⟩
  intro B hb ok
  by_contra! h
  exact (not_lt.mpr ((cert_iff T B x d hb hx).mp ok))
    ((smaller_loses T S x hs t ht top rest B hb h).trans_lt miss)
end Observations

section Blocks
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (c : ι → κ) (r : κ → ι) (x : ι → ℝ) (S : Finset κ) (d : ℝ)

/-- An observation of all relative differences in each component and
    of the absolute minimum in each selected component. -/
def RelCert : Prop :=
  ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) →
    (∀ i, y i - y (r (c i)) = x i - x (r (c i))) →
    (∀ k ∈ S, y (r k) = x (r k)) → d ≤ ∑ i, y i

def known : ℝ := ∑ i, (x i - x (r (c i)))
def mass (k : κ) : ℝ := (Finset.univ.filter (fun i => c i = k)).card * x (r k)

theorem weighted_sum (v : κ → ℝ) :
    (∑ i, v (c i)) =
      ∑ k, ((Finset.univ.filter (fun i => c i = k)).card : ℝ) * v k := by
  rw [← Finset.sum_fiberwise' Finset.univ c v]
  simp only [Finset.sum_const, nsmul_eq_mul]

theorem relative_iff (hr : ∀ k, c (r k) = k)
    (hm : ∀ i, x (r (c i)) ≤ x i) (hx : ∀ i, 0 ≤ x i) :
    RelCert c r x S d ↔ d - known c r x ≤ ∑ k ∈ S, mass c r x k := by
  let v : κ → ℝ := fun k => if k ∈ S then x (r k) else 0
  let z : ι → ℝ := fun i => x i - x (r (c i)) + v (c i)
  have hzr : ∀ k, z (r k) = v k := by
    intro k
    simp only [z, hr, sub_self, zero_add]
  have hs : (∑ i, z i) = known c r x + ∑ k ∈ S, mass c r x k := by
    unfold z
    rw [Finset.sum_add_distrib, weighted_sum c v]
    unfold known
    congr 1
    simp only [v, mul_ite, mul_zero, ← Finset.sum_filter, mass, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  constructor
  · intro ok
    have hz : ∀ i, 0 ≤ z i := by
      intro i
      apply add_nonneg (sub_nonneg.mpr (hm i))
      unfold v
      split
      · exact hx _
      · exact le_rfl
    have de : ∀ i, z i - z (r (c i)) = x i - x (r (c i)) := by
      intro i
      rw [hzr]
      exact add_sub_cancel_right _ _
    have he : ∀ k ∈ S, z (r k) = x (r k) :=
      fun k hk => (hzr k).trans (if_pos hk)
    linarith only [ok z hz de he, hs]
  · intro h y hy de he
    have hle : (∑ i, z i) ≤ ∑ i, y i := by
      apply Finset.sum_le_sum
      intro i _
      have ht : v (c i) ≤ y (r (c i)) := by
        unfold v
        split
        · exact (he _ (by assumption)).ge
        · exact hy _
      unfold z
      linarith only [ht, de i]
    linarith only [hs, h, hle]

theorem relative_minimum (hr : ∀ k, c (r k) = k)
    (hm : ∀ i, x (r (c i)) ≤ x i) (hx : ∀ i, 0 ≤ x i)
    (t : ℝ) (ht : 0 ≤ t) (top : ∀ k ∈ S, t ≤ mass c r x k)
    (rest : ∀ k, k ∉ S → mass c r x k ≤ t)
    (pass : d - known c r x ≤ ∑ k ∈ S, mass c r x k)
    (miss : (∑ k ∈ S, mass c r x k) - t < d - known c r x) :
    RelCert c r x S d ∧ ∀ B, RelCert c r x B d → S.card ≤ B.card := by
  refine ⟨(relative_iff c r x S d hr hm hx).mpr pass, ?_⟩
  intro B hb
  by_contra! h
  have hle := (relative_iff c r x B d hr hm hx).mp hb
  exact (not_lt.mpr hle) ((smaller_loses Finset.univ S (mass c r x)
    (Finset.subset_univ S) t ht top (fun i _ => rest i) B (Finset.subset_univ B) h).trans_lt miss)
end Blocks

section Concrete
open NumberField LocalTheory
variable (D : InitialThetaData.{0})

abbrev Site := {p // p ∈ D.badChars}
def prime (q : Site D) : Nat.Primes := ⟨q.val, D.badChars_prime _ q.property⟩
def excess (q : Site D) : ℝ :=
  (∑ i : Fin (nC D), gapHullAt D i (.finite (prime D q))) / (nC D : ℝ) -
    Joint.residueSum D (prime D q) / (nC D : ℝ)

theorem excess_nonneg (q : Site D) : 0 ≤ excess D q := by
  rw [excess, sub_nonneg]
  exact div_le_div_of_nonneg_right (Joint.residue_bounds D (prime D q)).2 (Nat.cast_nonneg _)


/-- The hidden contributions can be tested locally, without access to global R.
    Each is a weighted integer depth correction, after removing fractional parts. -/
def correction (p : Nat.Primes) (i : Fin (nC D)) (w : EE.loc D p) : ℤ :=
  ⌊rootRate D i p w⌋ - rootDepth D i p w

theorem correction_nonneg (p : Nat.Primes) (i : Fin (nC D)) (w : EE.loc D p) :
    0 ≤ correction D p i w := sub_nonneg.mpr (rootDepth_bounds D i p w).2

theorem correction_test (p : Nat.Primes) (i : Fin (nC D)) (w : EE.loc D p) (k : ℤ) :
    k ≤ correction D p i w ↔ EE.escape D i p w (⌊rootRate D i p w⌋ - k) := by
  rw [EE.escape_iff, correction]
  omega

abbrev Readings (p : Nat.Primes) := Fin (nC D) → EE.loc D p → ℤ
def credit (p : Nat.Primes) (k : Readings D p) : ℝ :=
  (∑ w : EE.loc D p, weight D.Fmod (.finite p) w *
    ∑ i : Fin (nC D), (k i w : ℝ) * Real.log p) / nC D

theorem excess_eq_credit (q : Site D) :
    excess D q = credit D (prime D q) (correction D (prime D q)) := by
  unfold excess credit Joint.residueSum Joint.residueAt
  simp_rw [gapHullAt_single]
  rw [← sub_div, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun w _ => ?_) rfl
  rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (fun a : ℝ => weight D.Fmod (.finite (prime D q)) w * a)
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Int.fract, correction, Int.cast_sub]
  ring

theorem credit_le (q : Site D) (k : Readings D (prime D q))
    (hk : ∀ i w, k i w ≤ 0 ∨
      EE.escape D i (prime D q) w (⌊rootRate D i (prime D q) w⌋ - k i w)) :
    credit D (prime D q) k ≤ excess D q := by
  rw [excess_eq_credit]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro w _
  apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by exact_mod_cast (prime D q).2.one_lt)).le
  apply Int.cast_le.mpr
  exact (hk i w).elim (fun h => h.trans (correction_nonneg D _ i w))
    ((correction_test D _ i w _).mpr)

/-- No unknown contribution outside the bad characteristics is assumed zero in V.
    This decomposition concerns the difference of hull volumes only. -/
theorem decompose :
    gap D = Joint.residueMean D + ∑ q ∈ D.badChars.attach, excess D q := by
  rw [gap_eq]
  simp_rw [EE.gap_finite]
  rw [Finset.sum_comm (s := Finset.univ) (t := D.badChars.attach)]
  unfold excess Joint.residueMean prime
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
  ring

def raw : ℝ := (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D))
def needed (bonus : ℝ) : ℝ := max 0 (raw D - Joint.residueMean D - bonus)
def labelGain : ℝ := D.rhsDataLit.rhs - D.rhsData.rhs

theorem gain_nonneg : 0 ≤ labelGain D := sub_nonneg.mpr D.rhs_le_rhsLit

theorem test_iff (b : ℝ) :
    -D.qPilot.absLogQ ≤ D.rhsData.rhs + b ↔
      needed D b ≤ ∑ q ∈ D.badChars.attach, excess D q := by
  have hn : 0 ≤ ∑ q ∈ D.badChars.attach, excess D q :=
    Finset.sum_nonneg fun q _ => excess_nonneg D q
  rw [needed, max_le_iff, and_iff_right hn, raw]
  have he : gap D = D.rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ -
    logVol D (hullOf D (vcI D)) := gap_eq_rhs_add D
  constructor <;> intro h <;> linarith only [he, decompose D, h]

theorem variant_iff :
    Corollary312Variant (concreteVariantData D) ↔
      needed D 0 ≤ ∑ q ∈ D.badChars.attach, excess D q := by
  rw [← test_iff, add_zero]
  exact variant_iff_le_rhs D

theorem literal_iff :
    Corollary312Variant (concreteVariantDataLit D) ↔
      needed D (labelGain D) ≤ ∑ q ∈ D.badChars.attach, excess D q := by
  rw [← test_iff, labelGain, show D.rhsData.rhs + (D.rhsDataLit.rhs - D.rhsData.rhs) = D.rhsDataLit.rhs by ring]
  rfl

/-- Only lower bounds on selected sites and on the label gain are required. -/
theorem certify (S : Finset (Site D)) (z : Site D → ℝ)
    (hz : ∀ q ∈ S, z q ≤ excess D q) (b : ℝ)
    (enough : needed D b ≤ ∑ q ∈ S, z q) :
    -D.qPilot.absLogQ ≤ D.rhsData.rhs + b := by
  apply (test_iff D b).mpr
  exact (enough.trans (Finset.sum_le_sum hz)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun q _ => Finset.mem_attach _ q)
      (fun i _ _ => excess_nonneg D i))

theorem certify_literal (S : Finset (Site D)) (z : Site D → ℝ)
    (hz : ∀ q ∈ S, z q ≤ excess D q) (b : ℝ) (hb : b ≤ labelGain D)
    (enough : needed D b ≤ ∑ q ∈ S, z q) :
    Corollary312Variant (concreteVariantDataLit D) := by
  change -D.qPilot.absLogQ ≤ D.rhsDataLit.rhs
  unfold labelGain at hb
  linarith only [hb, certify D S z hz b enough]

theorem certify_variant (S : Finset (Site D)) (z : Site D → ℝ)
    (hz : ∀ q ∈ S, z q ≤ excess D q)
    (enough : needed D 0 ≤ ∑ q ∈ S, z q) :
    Corollary312Variant (concreteVariantData D) := by
  apply (variant_iff_le_rhs D).mpr
  have h := certify D S z hz 0 enough
  rw [add_zero] at h
  exact h

/-- Exact instance-level minimum among certificates valid for the independent
    nonnegative relaxation. The implication to the concrete LANA target is unconditional
    given a certificate. No realizability of the other completions is used. -/
theorem site_minimum (S : Finset (Site D)) (t : ℝ) (ht : 0 ≤ t)
    (top : ∀ q ∈ S, t ≤ excess D q) (rest : ∀ q, q ∉ S → excess D q ≤ t)
    (pass : needed D 0 ≤ ∑ q ∈ S, excess D q)
    (miss : (∑ q ∈ S, excess D q) - t < needed D 0) :
    Corollary312Variant (concreteVariantData D) ∧
    Cert D.badChars.attach S (excess D) (needed D 0) ∧
    ∀ B : Finset (Site D), Cert D.badChars.attach B (excess D) (needed D 0) →
      S.card ≤ B.card := by
  have h := minimum_certificate D.badChars.attach S (excess D) (needed D 0)
    (fun q _ => Finset.mem_attach _ q) (fun q _ => excess_nonneg D q) t ht top
    (fun q _ => rest q) pass miss
  exact ⟨certify_variant D S _ (fun _ _ => le_rfl) pass, h.1,
    fun B => h.2 B (fun q _ => Finset.mem_attach _ q)⟩

/-- A bound directly in terms of local escape tests on the chosen sites. -/
theorem via_tests (S : Finset (Site D)) (k : ∀ q : Site D, Readings D (prime D q))
    (hk : ∀ q ∈ S, ∀ i w, k q i w ≤ 0 ∨ EE.escape D i (prime D q) w
      (⌊rootRate D i (prime D q) w⌋ - k q i w))
    (enough : needed D 0 ≤ ∑ q ∈ S, credit D (prime D q) (k q)) :
    Corollary312Variant (concreteVariantData D) ∧
      Corollary312Variant (concreteVariantDataLit D) := by
  have hz : ∀ q ∈ S, credit D (prime D q) (k q) ≤ excess D q :=
    fun q hq => credit_le D q (k q) (hk q hq)
  exact ⟨certify_variant D S _ hz enough, certify_literal D S _ hz 0 (gain_nonneg D) enough⟩

/-- Consequence with relative data on groups of bad primes. -/
theorem via_relative {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : Site D → κ) (r : κ → Site D) (S : Finset κ)
    (hr : ∀ k, c (r k) = k)
    (hm : ∀ i, excess D (r (c i)) ≤ excess D i)
    (enough : needed D 0 - known c r (excess D) ≤ ∑ k ∈ S, mass c r (excess D) k) :
    Corollary312Variant (concreteVariantData D) := by
  have h := (relative_iff c r (excess D) S (needed D 0) hr hm (excess_nonneg D)).mpr enough
  have he := h (excess D) (excess_nonneg D) (fun _ => rfl) (fun _ _ => rfl)
  exact (variant_iff D).mpr he

/-- Exact equivalence for each S. It suffices to give integer escape thresholds
    at those sites. Other sites need no witnesses. -/
def Witnesses (S : Finset (Site D)) (b : ℝ) : Prop :=
  ∃ k : ∀ q : Site D, Readings D (prime D q),
    (∀ q ∈ S, ∀ i w, k q i w ≤ 0 ∨ EE.escape D i (prime D q) w
      (⌊rootRate D i (prime D q) w⌋ - k q i w)) ∧
    needed D b ≤ ∑ q ∈ S, credit D (prime D q) (k q)

theorem witnesses_iff (S : Finset (Site D)) (b : ℝ) :
    Witnesses D S b ↔ needed D b ≤ ∑ q ∈ S, excess D q := by
  constructor
  · rintro ⟨k,hk,he⟩
    exact he.trans (Finset.sum_le_sum fun q hq => credit_le D q (k q) (hk q hq))
  · intro h
    refine ⟨fun q => correction D (prime D q), ?_, ?_⟩
    · intro q _ i w
      exact Or.inr ((correction_test D _ _ _ _).mp le_rfl)
    · exact h.trans_eq (Finset.sum_congr rfl fun q _ => excess_eq_credit D q)

theorem witnesses_iff_cert (S : Finset (Site D)) (b : ℝ) :
    Witnesses D S b ↔ Cert D.badChars.attach S (excess D) (needed D b) := by
  rw [witnesses_iff, cert_iff _ _ _ _ (fun q _ => Finset.mem_attach _ q)
    (fun q _ => excess_nonneg D q)]

theorem variant_iff_witnesses :
    Corollary312Variant (concreteVariantData D) ↔ ∃ S, Witnesses D S 0 := by
  constructor
  · intro h
    exact ⟨_, (witnesses_iff D _ _).mpr ((variant_iff D).mp h)⟩
  · rintro ⟨S,k,hk,he⟩
    exact (via_tests D S k hk he).1

theorem literal_iff_witnesses :
    Corollary312Variant (concreteVariantDataLit D) ↔ ∃ S, Witnesses D S (labelGain D) := by
  constructor
  · intro h
    exact ⟨_, (witnesses_iff D _ _).mpr ((literal_iff D).mp h)⟩
  · rintro ⟨S,h⟩
    exact certify_literal D S (excess D) (fun _ _ => le_rfl) _ le_rfl
      ((witnesses_iff D S _).mp h)

/-- Eliminate sites where the arithmetic determines every integer correction already. -/
def fixed (q : Site D) : Prop :=
  (prime D q : ℕ) ≠ 2 ∧ ∀ w : EE.loc D (prime D q),
    ramIdx D.Kt (sectPlace D.placeSect w) ≤ (prime D q : ℕ) - 2

theorem fixed_zero (q : Site D) (h : fixed D q) : excess D q = 0 := by
  rw [excess_eq_credit, credit]
  have hh (i : Fin (nC D)) (w : EE.loc D (prime D q)) : correction D (prime D q) i w = 0 := by
    rw [correction, rootDepth_eq_floor D i _ w h.1 (h.2 w), sub_self]
  simp [hh]

def remaining : Finset (Site D) := D.badChars.attach.filter fun q => ¬fixed D q

theorem remaining_sum :
    ∑ q ∈ remaining D, excess D q = ∑ q ∈ D.badChars.attach, excess D q := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro q hq hn
  apply fixed_zero D q
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨hq,h⟩)

theorem only_remaining :
    (Corollary312Variant (concreteVariantData D) ↔ Witnesses D (remaining D) 0) ∧
    (Corollary312Variant (concreteVariantDataLit D) ↔
      Witnesses D (remaining D) (labelGain D)) := by
  rw [variant_iff, literal_iff, witnesses_iff, witnesses_iff, remaining_sum]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem all_fixed (hf : ∀ q, fixed D q) :
    (Corollary312Variant (concreteVariantData D) ↔ raw D ≤ Joint.residueMean D) ∧
    (Corollary312Variant (concreteVariantDataLit D) ↔
      raw D ≤ Joint.residueMean D + labelGain D) := by
  have hz : ∑ q ∈ D.badChars.attach, excess D q = 0 :=
    Finset.sum_eq_zero fun q _ => fixed_zero D q (hf q)
  rw [variant_iff,literal_iff,hz,needed,needed,max_le_iff,max_le_iff]
  constructor <;> constructor <;> intro h
  · linarith only [h.2]
  · exact ⟨le_rfl,by linarith only [h]⟩
  · linarith only [h.2]
  · exact ⟨le_rfl,by linarith only [h]⟩

/-- The p=13 example requires an estimate on V after all local corrections vanish.
    Only the numerical and ramification hypotheses used here are assumed. -/
theorem thirteen (hp : ∀ q : Site D, (prime D q : ℕ) = 13)
    (he : ∀ (q : Site D) (w : EE.loc D (prime D q)),
      ramIdx D.Kt (sectPlace D.placeSect w) ≤ 11) :
    remaining D = ∅ ∧ gap D = Joint.residueMean D ∧
    (Corollary312Variant (concreteVariantData D) ↔ raw D ≤ Joint.residueMean D) := by
  have hf : ∀ q, fixed D q := by
    intro q
    refine ⟨by rw [hp q]; decide, ?_⟩
    intro w
    exact (he q w).trans (by rw [hp q])
  have hempty : remaining D = ∅ := by
    ext q
    simp [remaining,hf q]
  refine ⟨hempty, ?_, (all_fixed D hf).1⟩
  rw [decompose, ← remaining_sum, hempty, Finset.sum_empty, add_zero]

end Concrete


section LiteralSites
open LocalTheory NumberField CarryMinimum
variable (D : InitialThetaData.{0})

theorem sum_over_bad (f : RationalPlace → ℝ) (hf : f .infinite = 0)
    (hz : ∀ p : Nat.Primes, (p : ℕ) ∉ D.badChars → f (.finite p) = 0) :
    (∑ᶠ t, f t) = ∑ q ∈ D.badChars.attach, f (.finite (prime D q)) := by
  have hs : Function.support f ⊆ ↑(badPrimePlaces D) := by
    intro t ht
    rcases t with p | _
    · by_contra h
      apply ht
      apply hz
      intro hp
      apply h
      simp only [badPrimePlaces, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨p,hp,rfl⟩
    · exact absurd hf ht
  rw [finsum_eq_sum_of_support_subset _ hs, badPrimePlaces, Finset.sum_image]
  · rfl
  · intro p _ q _ h
    have hh := congrArg Subtype.val (RationalPlace.finite.inj h)
    exact Subtype.ext hh

theorem min_zero (i : Fin (nC D)) (p : Nat.Primes) (hp : (p : ℕ) ∉ D.badChars) :
    minimumAt D i (.finite p) = 0 := by
  have hh (w : EE.loc D p) : rootDepth D i p w = 0 :=
    (depth_zero_of_good D i p w (not_isBadK_of_notMem D
      (by rw [residueChar_sectPlace D.placeSect]; exact hp))).2
  simp [minimumAt, lowest, hh]

def advantage (q : Site D) : ℝ :=
  (∑ i : Fin (nC D), (depthAt D i (.finite (prime D q)) -
    minimumAt D i (.finite (prime D q)))) / nC D

theorem labelGain_sum : labelGain D = ∑ q ∈ D.badChars.attach, advantage D q := by
  have he : labelGain D = meanDepth D - meanMinimum D := label_gain D
  have hd (i : Fin (nC D)) := sum_over_bad D (depthAt D i) rfl (depthAt_zero D i)
  have hm (i : Fin (nC D)) := sum_over_bad D (minimumAt D i) rfl (min_zero D i)
  rw [he,meanDepth,meanMinimum,← sub_div,← Finset.sum_sub_distrib]
  simp_rw [hd,hm,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := D.badChars.attach)]
  unfold advantage
  rw [Finset.sum_div]

def literalAmount (q : Site D) : ℝ := excess D q + advantage D q

def anchor (i : Fin (nC D)) : Lab D i := InitialThetaData.distinguished _ i

def tupleCorr (p : Nat.Primes) (i : Fin (nC D)) (c : Lab D i → EE.loc D p) : ℤ :=
  ⌊rootRate D i p (c (anchor D i))⌋ - lowest D i p c

theorem tuple_nonneg (p : Nat.Primes) (i : Fin (nC D)) (c : Lab D i → EE.loc D p) :
    0 ≤ tupleCorr D p i c :=
  sub_nonneg.mpr ((lowest_le D i p c _).trans (rootDepth_bounds D i p _).2)

/-- One label may witness the required credit of a whole tuple. -/
theorem one_label (p : Nat.Primes) (i : Fin (nC D)) (c : Lab D i → EE.loc D p) (k : ℤ) :
    k ≤ tupleCorr D p i c ↔
    ∃ l : Lab D i, EE.escape D i p (c l) (⌊rootRate D i p (c (anchor D i))⌋ - k) := by
  unfold tupleCorr
  constructor
  · intro h
    refine ⟨(exists_lowest D i p c).choose, (EE.escape_iff D i p _ _).mpr ?_⟩
    unfold lowest at h
    omega
  · rintro ⟨l,hl⟩
    have he := (lowest_le D i p c l).trans ((EE.escape_iff D i p _ _).mp hl)
    omega

abbrev Tuples (p : Nat.Primes) := ∀ i : Fin (nC D), (Lab D i → EE.loc D p) → ℤ

def earnings (p : Nat.Primes) (k : Tuples D p) : ℝ :=
  (∑ i : Fin (nC D), ∑ c : Lab D i → EE.loc D p, tupleWeight (.finite p) c *
    ((k i c : ℝ) * Real.log p)) / nC D

theorem literalAmount_eq (q : Site D) :
    literalAmount D q = earnings D (prime D q) (tupleCorr D (prime D q)) := by
  rw [literalAmount,excess_eq_credit,credit, advantage,earnings, ← add_div]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  refine congrArg₂ (· / ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  let p := prime D q
  let f := fun w : EE.loc D p => (correction D p i w : ℝ) * Real.log p
  let g := fun w : EE.loc D p => (rootDepth D i p w : ℝ) * Real.log p
  let l := anchor D i
  have hf := sum_prod_tuple_mul_coord (weight D.Fmod (.finite p))
    (weight_sum_one D.Fmod _) f l
  have hg := sum_prod_tuple_mul_coord (weight D.Fmod (.finite p))
    (weight_sum_one D.Fmod _) g l
  change (∑ w, weight D.Fmod (.finite p) w * f w) +
    ((∑ w, weight D.Fmod (.finite p) w * g w) - minimumAt D i (.finite p)) = _
  rw [← hf,← hg,minimumAt,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [f,g,l,tupleWeight,tupleCorr,correction,Int.cast_sub,p]
  ring

theorem amount_nonneg (q : Site D) : 0 ≤ literalAmount D q := by
  rw [literalAmount_eq, earnings]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
      (mul_nonneg (by exact_mod_cast tuple_nonneg D (prime D q) i c)
        (Real.log_pos (by exact_mod_cast (prime D q).2.one_lt)).le)) (Nat.cast_nonneg _)

theorem literal_by_site :
    Corollary312Variant (concreteVariantDataLit D) ↔
      needed D 0 ≤ ∑ q ∈ D.badChars.attach, literalAmount D q := by
  have he := Finset.sum_nonneg (s := D.badChars.attach) (fun q _ => excess_nonneg D q)
  have hm := Finset.sum_nonneg (s := D.badChars.attach) (fun q _ => amount_nonneg D q)
  rw [literal_iff,needed,needed,max_le_iff,max_le_iff,and_iff_right he,and_iff_right hm,
    labelGain_sum]
  unfold literalAmount
  rw [Finset.sum_add_distrib]
  constructor <;> intro h <;> linarith only [h]

def LitEvidence (S : Finset (Site D)) : Prop :=
  ∃ k : ∀ q : Site D, Tuples D (prime D q),
    (∀ q ∈ S, ∀ i c, k q i c ≤ 0 ∨ ∃ l : Lab D i,
      EE.escape D i (prime D q) (c l)
        (⌊rootRate D i (prime D q) (c (anchor D i))⌋ - k q i c)) ∧
    needed D 0 ≤ ∑ q ∈ S, earnings D (prime D q) (k q)

theorem evidence_iff (S : Finset (Site D)) :
    LitEvidence D S ↔ needed D 0 ≤ ∑ q ∈ S, literalAmount D q := by
  constructor
  · rintro ⟨k,hk,h⟩
    apply h.trans
    apply Finset.sum_le_sum
    intro q hq
    rw [literalAmount_eq]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by exact_mod_cast (prime D q).2.one_lt)).le
    apply Int.cast_le.mpr
    exact (hk q hq i c).elim (fun h0 => h0.trans (tuple_nonneg D _ i c))
      ((one_label D _ i c _).mpr)
  · intro h
    refine ⟨fun q => tupleCorr D (prime D q), ?_, ?_⟩
    · intro q _ i c
      exact Or.inr ((one_label D _ _ _ _).mp le_rfl)
    · exact h.trans_eq (Finset.sum_congr rfl fun q _ => literalAmount_eq D q)

theorem literal_iff_evidence :
    Corollary312Variant (concreteVariantDataLit D) ↔ ∃ S, LitEvidence D S := by
  constructor
  · intro h
    exact ⟨_, (evidence_iff D _).mpr ((literal_by_site D).mp h)⟩
  · rintro ⟨S,h⟩
    exact (literal_by_site D).mpr (((evidence_iff D S).mp h).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun q _ => Finset.mem_attach _ q)
        (fun q _ _ => amount_nonneg D q)))

theorem literal_minimum (S : Finset (Site D)) (t : ℝ) (ht : 0 ≤ t)
    (top : ∀ q ∈ S, t ≤ literalAmount D q)
    (rest : ∀ q, q ∉ S → literalAmount D q ≤ t)
    (pass : needed D 0 ≤ ∑ q ∈ S, literalAmount D q)
    (miss : (∑ q ∈ S, literalAmount D q) - t < needed D 0) :
    Corollary312Variant (concreteVariantDataLit D) ∧ LitEvidence D S ∧
    ∀ B, LitEvidence D B → S.card ≤ B.card := by
  have hs := (evidence_iff D S).mpr pass
  refine ⟨(literal_iff_evidence D).mpr ⟨S,hs⟩,hs,?_⟩
  intro B hb
  by_contra! h
  have hle := (evidence_iff D B).mp hb
  exact (not_lt.mpr hle) ((smaller_loses D.badChars.attach S (literalAmount D)
    (fun q _ => Finset.mem_attach _ q) t ht top (fun q _ => rest q) B
    (fun q _ => Finset.mem_attach _ q) h).trans_lt miss)

theorem evidence_iff_cert (S : Finset (Site D)) :
    LitEvidence D S ↔ Cert D.badChars.attach S (literalAmount D) (needed D 0) := by
  rw [evidence_iff, cert_iff _ _ _ _ (fun q _ => Finset.mem_attach _ q)
    (fun q _ => amount_nonneg D q)]

theorem zero_evidence_iff :
    LitEvidence D ∅ ↔ (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤
      logVol D (hullOf D (vcI D)) + Joint.residueMean D := by
  rw [evidence_iff, Finset.sum_empty, needed, max_le_iff, and_iff_right le_rfl, raw]
  constructor <;> intro h <;> linarith only [h]

theorem literal_homogeneous_fixed (hf : ∀ q, fixed D q)
    (hh : ∀ (i : Fin (nC D)) (p : Nat.Primes) (u v : EE.loc D p),
      rootDepth D i p u = rootDepth D i p v) :
    Corollary312Variant (concreteVariantDataLit D) ↔ LitEvidence D ∅ := by
  rw [literal_iff_variant_of_homogeneous D hh,(all_fixed D hf).1,zero_evidence_iff,raw]
  constructor <;> intro h <;> linarith only [h]

/-- The inter-site differences here are an extra observation, not a claim
    that arbitrary sites are connected by the arithmetic. -/
theorem literal_relative {κ : Type} [Fintype κ] [DecidableEq κ]
    (c : Site D → κ) (r : κ → Site D) (S : Finset κ)
    (hr : ∀ k, c (r k) = k)
    (hm : ∀ i, literalAmount D (r (c i)) ≤ literalAmount D i)
    (enough : needed D 0 - known c r (literalAmount D) ≤
       ∑ k ∈ S, mass c r (literalAmount D) k) :
    Corollary312Variant (concreteVariantDataLit D) := by
  have h := (relative_iff c r (literalAmount D) S (needed D 0) hr hm (amount_nonneg D)).mpr enough
  exact (literal_by_site D).mpr
    (h (literalAmount D) (amount_nonneg D) (fun _ => rfl) (fun _ _ => rfl))
end LiteralSites

end Iut.CarryBridge
end


-- Kernel dependency audit
#print axioms Iut.CarryMinimum.proj_lit
#print axioms Iut.CarryMinimum.scale_vol
#print axioms Iut.CarryMinimum.arch_packet
#print axioms Iut.CarryMinimum.packet_support
#print axioms Iut.CarryMinimum.orbit_subset
#print axioms Iut.CarryMinimum.orbit_hull
#print axioms Iut.CarryMinimum.minimum_hull
#print axioms Iut.CarryMinimum.minimum_loss
#print axioms Iut.CarryMinimum.exists_lowest
#print axioms Iut.CarryMinimum.lowest_le
#print axioms Iut.CarryMinimum.minimum_packet
#print axioms Iut.CarryMinimum.literal_exact
#print axioms Iut.CarryMinimum.literal_iff_minimum
#print axioms Iut.CarryMinimum.homogeneous_depth
#print axioms Iut.CarryMinimum.literal_iff_variant_of_homogeneous
#print axioms Iut.CarryMinimum.label_gain
#print axioms Iut.CarryMinimum.no_gain_of_single_fibres
#print axioms Iut.CarryBridge.same_volume_iff
#print axioms Iut.CarryBridge.strong_iff
#print axioms Iut.CarryBridge.agrees_change
#print axioms Iut.CarryBridge.agrees_base
#print axioms Iut.CarryBridge.splits_iff
#print axioms Iut.CarryBridge.least_bound
#print axioms Iut.CarryBridge.pair_seven
#print axioms Iut.CarryBridge.literal_splits_iff
#print axioms Iut.CarryBridge.literal_least
#print axioms Iut.CarryBridge.cert_iff
#print axioms Iut.CarryBridge.omitted_pair
#print axioms Iut.CarryBridge.smaller_loses
#print axioms Iut.CarryBridge.minimum_certificate
#print axioms Iut.CarryBridge.weighted_sum
#print axioms Iut.CarryBridge.relative_iff
#print axioms Iut.CarryBridge.relative_minimum
#print axioms Iut.CarryBridge.excess_nonneg
#print axioms Iut.CarryBridge.correction_nonneg
#print axioms Iut.CarryBridge.correction_test
#print axioms Iut.CarryBridge.excess_eq_credit
#print axioms Iut.CarryBridge.credit_le
#print axioms Iut.CarryBridge.decompose
#print axioms Iut.CarryBridge.gain_nonneg
#print axioms Iut.CarryBridge.test_iff
#print axioms Iut.CarryBridge.variant_iff
#print axioms Iut.CarryBridge.literal_iff
#print axioms Iut.CarryBridge.certify
#print axioms Iut.CarryBridge.certify_literal
#print axioms Iut.CarryBridge.certify_variant
#print axioms Iut.CarryBridge.site_minimum
#print axioms Iut.CarryBridge.via_tests
#print axioms Iut.CarryBridge.via_relative
#print axioms Iut.CarryBridge.witnesses_iff
#print axioms Iut.CarryBridge.witnesses_iff_cert
#print axioms Iut.CarryBridge.variant_iff_witnesses
#print axioms Iut.CarryBridge.literal_iff_witnesses
#print axioms Iut.CarryBridge.fixed_zero
#print axioms Iut.CarryBridge.remaining_sum
#print axioms Iut.CarryBridge.only_remaining
#print axioms Iut.CarryBridge.all_fixed
#print axioms Iut.CarryBridge.thirteen
#print axioms Iut.CarryBridge.sum_over_bad
#print axioms Iut.CarryBridge.min_zero
#print axioms Iut.CarryBridge.labelGain_sum
#print axioms Iut.CarryBridge.tuple_nonneg
#print axioms Iut.CarryBridge.one_label
#print axioms Iut.CarryBridge.literalAmount_eq
#print axioms Iut.CarryBridge.amount_nonneg
#print axioms Iut.CarryBridge.literal_by_site
#print axioms Iut.CarryBridge.evidence_iff
#print axioms Iut.CarryBridge.literal_iff_evidence
#print axioms Iut.CarryBridge.literal_minimum
#print axioms Iut.CarryBridge.evidence_iff_cert
#print axioms Iut.CarryBridge.zero_evidence_iff
#print axioms Iut.CarryBridge.literal_homogeneous_fixed
#print axioms Iut.CarryBridge.literal_relative
