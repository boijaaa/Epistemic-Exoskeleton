import PoleLedger

noncomputable section
namespace Iut.Sensor20
open NumberField Wall Multiradial Multiradial.Theater Multiradial.PrimeStrip
open scoped Classical

section
variable {K : Type} [NormedField K]
def ray (S : Set (Kˣ × Kˣ)) : Set Kˣ := {x | (x, x^4) ∈ S}
def initial (A : Set Kˣ) (x : Kˣ) : Prop :=
  x ∈ A ∧ x ≠ 1 ∧ ∀ y ∈ A, y ≠ 1 → ∃ z ∈ A, x*z = y
def first (A : Set Kˣ) : Kˣ :=
  if h : ∃ x, initial A x then Classical.choose h else 1

theorem initial_pow (r x : Kˣ) (hr : ‖(r:K)‖ < 1) :
    initial (Set.range (fun k : ℕ => r^k)) x ↔ x = r := by
  have hne : r ≠ 1 := by intro he; rw [he,Units.val_one,norm_one] at hr; exact lt_irrefl _ hr
  constructor
  · rintro ⟨⟨a,rfl⟩,ha,h⟩
    obtain ⟨_,⟨b,rfl⟩,he⟩ := h r ⟨1,pow_one _⟩ hne
    have hp : 0 < a := Nat.pos_of_ne_zero fun h0 => ha (by rw [h0,pow_zero])
    rw [← pow_add] at he
    have ht := congrArg (fun u : Kˣ => ‖(u:K)‖) he
    simp only [Units.val_pow_eq_pow_val,norm_pow] at ht
    have hn : 0 < ‖(r:K)‖ := norm_pos_iff.mpr r.ne_zero
    have hk : a+b = 1 := by
      apply (pow_right_strictAnti₀ hn hr).injective
      rw [pow_one]
      exact ht
    rw [show a = 1 by omega, pow_one]
  · rintro rfl
    refine ⟨⟨1,pow_one _⟩, hne, ?_⟩
    rintro _ ⟨a,rfl⟩ ha
    cases a with
    | zero => exact (ha (pow_zero r)).elim
    | succ n => exact ⟨r^n,⟨n,rfl⟩,(pow_succ' r n).symm⟩

theorem read_pow (r : Kˣ) (hr : ‖(r:K)‖ < 1 ∨ r = 1) :
    first (Set.range (fun k : ℕ => r^k)) = r := by
  rcases hr with h|h
  · have hh : ∃ x, initial (Set.range (fun k : ℕ => r^k)) x :=
      ⟨r, (initial_pow r r h).mpr rfl⟩
    rw [first,dif_pos hh]
    exact (initial_pow r _ h).mp (Classical.choose_spec hh)
  · subst r
    have hs : ¬ ∃ x, initial (Set.range (fun k : ℕ => (1:Kˣ)^k)) x := by
      rintro ⟨_,⟨n,rfl⟩,hne,_⟩
      exact hne (one_pow _)
    rw [first,dif_neg hs]

theorem remove_phase {ζ r : Kˣ} {m : ℕ} (hm : Nat.Coprime 3 m)
    (hζ : ζ ^ m = 1) (h : ζ * r^4 = (ζ*r)^4) : ζ = 1 := by
  rw [mul_pow] at h
  have he : ζ = ζ^4 := mul_right_cancel h
  have h3 : ζ^3 = 1 := by
    have hz : ζ^3*ζ = 1*ζ := by rw [one_mul,← pow_succ,← he]
    exact mul_right_cancel hz
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h3) (orderOf_dvd_of_pow_eq_one hζ)
  rw [hm.gcd_eq_one] at ho
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ho)
end
end Iut.Sensor20
end

noncomputable section
namespace Iut.Sensor20
open NumberField Wall Multiradial Multiradial.Theater Multiradial.PrimeStrip
open scoped Classical

variable (D : InitialThetaData.{0})
def idx1 : Fin (nC D) := ⟨0,nC_pos D⟩
def idx2 : Fin (nC D) := ⟨1,by
  have h : 5 ≤ D.ℓ := D.prime.five_le
  unfold nC
  omega⟩
theorem cop : Nat.Coprime 3 (2 * D.ℓ) := by
  have hn : 3 ≠ D.ℓ := by have h : 5 ≤ D.ℓ := D.prime.five_le; omega
  exact (by decide : Nat.Coprime 3 2).mul_right
    ((Nat.coprime_primes Nat.prime_three D.prime.ℓ_prime).mpr hn)

variable (v : Vnon D)
abbrev Family := Fin (nC D) → (Kv D v)ˣ
abbrev Code := Fin (nC D) → PsiLGP.HG v

/-- The collector accepts the indexed Kummer map and the observed set. -/
def pairs (f : Family D v → Code D v) (B : Set (Code D v)) : Set ((Kv D v)ˣ × (Kv D v)ˣ) :=
  {z | ∃ u, f u ∈ B ∧ (u (idx1 D),u (idx2 D)) = z}
def observed := pairs D v (PsiLGP.kumVec v) ↑(PsiLGP.psiLGP v)
def read := first (ray (observed D v))

theorem paired (x y : (Kv D v)ˣ) :
    (x,y) ∈ observed D v ↔ ∃ ζ : (Kv D v)ˣ, ζ ^ (2*D.ℓ) = 1 ∧
      ∃ n : ℕ, x = ζ * (PsiLGP.gaussUnit v (idx1 D))^n ∧
        y = ζ * ((PsiLGP.gaussUnit v (idx1 D))^n)^4 := by
  have h2 : PsiLGP.gaussUnit v (idx2 D) = (PsiLGP.gaussUnit v (idx1 D)) ^ 4 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, PsiLGP.coe_gaussUnit_eq_qroot,PsiLGP.coe_gaussUnit_eq_qroot]
    norm_num [idx1,idx2]
  constructor
  · rintro ⟨u,⟨w,hw,he⟩,hx⟩
    obtain rfl := PsiLGP.kumVec_injective v he
    obtain ⟨ζ,hζ,n,rfl⟩ := (PsiLGP.mem_perpUnits_iff v).mp hw
    rw [Prod.mk.injEq] at hx
    exact ⟨ζ,hζ,n,hx.1.symm,by rw [← hx.2, h2,← pow_mul,← pow_mul, mul_comm 4]⟩
  · rintro ⟨ζ,hζ,n,rfl,rfl⟩
    let u : Family D v := fun j => ζ * PsiLGP.gaussUnit v j ^ n
    refine ⟨u,⟨u,⟨ζ,hζ,n,rfl⟩,rfl⟩,?_⟩
    dsimp only [u]
    rw [h2,← pow_mul,← pow_mul, mul_comm 4]

theorem selected_ray : ray (observed D v) =
    Set.range (fun n : ℕ => PsiLGP.gaussUnit v (idx1 D)^n) := by
  ext x
  change (x,x^4) ∈ observed D v ↔ _
  rw [paired]
  constructor
  · rintro ⟨ζ,hζ,n,rfl,he⟩
    have hh := remove_phase (cop D) hζ he.symm
    exact ⟨n,by rw [hh, one_mul]⟩
  · rintro ⟨n,rfl⟩
    exact ⟨1, one_pow _, n, (one_mul _).symm, (one_mul _).symm⟩

theorem exact_root :
    (read D v : Kv D v) = D.qroot (D.V.sectFin v) := by
  have h : (PsiLGP.gaussUnit v (idx1 D) : Kv D v) = D.qroot (D.V.sectFin v) := by
    rw [PsiLGP.coe_gaussUnit_eq_qroot]
    norm_num [idx1]
  have hi : ‖(PsiLGP.gaussUnit v (idx1 D) : Kv D v)‖ < 1 ∨
      PsiLGP.gaussUnit v (idx1 D) = 1 := by
    by_cases hb : IsBadK D (D.V.sectFin v)
    · exact Or.inl (PsiLGP.norm_gaussUnit_lt_one hb _)
    · exact Or.inr (Units.ext (h.trans (qrootOf_of_not D hb)))
  rw [read, selected_ray, read_pow _ hi, h]
end Iut.Sensor20
end

noncomputable section
namespace Iut.Sensor20
open NumberField Wall Multiradial Multiradial.Theater Multiradial.PrimeStrip
open scoped Classical

open HodgeTheater
variable (D : InitialThetaData.{0})
set_option maxHeartbeats 1500000
/-- Coordinate (c), invariant through both indeterminacies in the fixed model. -/
def modProj (P : Input D) (z : MRRep (raw D) P) : Set (Raw.ModAmbient D) :=
  Quotient.lift (fun x : (raw D).F.obj P => x.2.2.2.1)
    (by rintro a b ⟨σ,β,rfl⟩; rfl) z.orbit

theorem mod_alg (P : Input D) :
    modProj D P (alg D P) = Set.range (fun y : D.Fmodˣ => Global.locMod D (y:D.Fmod)) := by
  change Raw.modRun D P = _
  exact Global.MMODk_eq _

theorem single_coordinate (P : Input D) (v : Vnon D) :
    Set.InjOn (fun z : Raw.ModAmbient D => z.1 v) (modProj D P (alg D P)) := by
  rw [mod_alg]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
  have eq : LogLink.embFin D v a = LogLink.embFin D v b := he
  rw [LogLink.embFin,LogLink.embFin] at eq
  have ht := (algebraMap D.Fmod D.Kt).injective ((FinitePlace.embedding _).injective eq)
  rw [ht]

/-- The finite-integral rows of (c), with zero adjoined. -/
def shifts (P : Input D) (z : MRRep (raw D) P) : Set (Raw.ModAmbient D) :=
  {a | (a = Global.locMod D 0 ∨ a ∈ modProj D P z) ∧ ∀ w, ‖a.1 w‖ ≤ 1}

theorem shifts_iff (P : Input D) (a : Raw.ModAmbient D) :
    a ∈ shifts D P (alg D P) ↔ ∃ x : D.Fmod, Global.locMod D x = a ∧ ∀ w : Vnon D, w x ≤ 1 := by
  rw [shifts,mod_alg,Set.mem_setOf_eq]
  constructor
  · rintro ⟨h,hu⟩
    have hx : ∃ x : D.Fmod, Global.locMod D x = a := by
      rcases h with h|⟨x,h⟩
      · exact ⟨0,h.symm⟩
      · exact ⟨x,h⟩
    obtain ⟨x,rfl⟩ := hx
    exact ⟨x,rfl,fun w => (LogLink.norm_embFin_le_one_iff D w x).mp (hu w)⟩
  · rintro ⟨x,rfl,h⟩
    refine ⟨?_,fun w => (LogLink.norm_embFin_le_one_iff D w x).mpr (h w)⟩
    by_cases hx : x = 0
    · exact Or.inl (by rw [hx])
    · exact Or.inr ⟨Units.mk0 x hx,rfl⟩
end Iut.Sensor20
end

noncomputable section
namespace Iut.Sensor20
open NumberField Wall Multiradial Multiradial.Theater Multiradial.PrimeStrip
open scoped Classical

open TateCurvesTheta WeierstrassCurve
variable (D : InitialThetaData.{0}) (v : Vnon D)
set_option maxHeartbeats 1200000

/-- This relation only consumes a root, its exponent, and local field operations. -/
def anchored (m : ℕ) (r : (Kv D v)ˣ) (x : Kv D v) : Prop :=
  ∃ t : TateParameter (Kv D v), t.q = r^m ∧ t.tateJ = x

theorem anchored_unique (m : ℕ) (r : (Kv D v)ˣ) {x y : Kv D v}
    (hx : anchored D v m r x) (hy : anchored D v m r y) : x = y := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  have he : s = t := by
    have hh := hs.trans ht.symm
    cases s
    cases t
    simp_all
  rw [he]

theorem anchored_local (hv : v ∈ D.VBad) :
    anchored D v (2*D.ℓ) (read D v) (LogLink.embFin D v D.jmod) := by
  have h := LogLink.isBadK_sectFin hv
  refine ⟨(D.tate.S _ h).t, ?_, ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val,exact_root]
    exact (qrootOf_spec D h).symm
  · rw [TateStructure.tateJ_eq, LogLink.embFin]
    change _ = FinitePlace.embedding _ (algebraMap D.F D.Kt D.E.j)
    rw [j_eq_div]
    simp only [curveKw,curveK,WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_pow,map_div₀]

def hits (P : Input D) (z : MRRep (raw D) P) (m : ℕ) (r : (Kv D v)ˣ) :=
  {a : Raw.ModAmbient D | a ∈ modProj D P z ∧ anchored D v m r (a.1 v)}

theorem hit_unique (P : Input D) (hv : v ∈ D.VBad) :
    hits D v P (alg D P) (2*D.ℓ) (read D v) = {Global.locMod D D.jmod} := by
  have hn : D.jmod ≠ 0 := by
    intro h
    have hJ : D.E.j = 0 := congrArg (algebraMap D.Fmod D.F) h
    exact Source17.translated_ne_zero D 0 (by rw [hJ,Nat.cast_zero,sub_zero])
  have hj : Global.locMod D D.jmod ∈ modProj D P (alg D P) := by
    rw [mod_alg]
    exact ⟨Units.mk0 D.jmod hn,rfl⟩
  ext a
  rw [hits,Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha,hh⟩
    exact single_coordinate D P v ha hj (anchored_unique D v _ _ hh (anchored_local D v hv))
  · rintro rfl
    exact ⟨hj,anchored_local D v hv⟩

def solves (m : ℕ) (r : (Kv D v)ˣ) (x : D.Fmod) :=
  anchored D v m r (LogLink.embFin D v x)

theorem solve_iff (hv : v ∈ D.VBad) (x : D.Fmod) :
    solves D v (2*D.ℓ) (read D v) x ↔ x = D.jmod := by
  constructor
  · intro hx
    have he := anchored_unique D v _ _ hx (anchored_local D v hv)
    rw [LogLink.embFin, LogLink.embFin] at he
    exact (algebraMap D.Fmod D.Kt).injective ((FinitePlace.embedding _).injective he)
  · rintro rfl
    exact anchored_local D v hv
end Iut.Sensor20
end

noncomputable section
namespace Iut.Sensor20
open NumberField Wall Multiradial Multiradial.Theater Multiradial.PrimeStrip
open scoped Classical

open LocalTheory Scope17 Source17
variable (D : InitialThetaData.{0})
/-- This step uses the typed (ii)(b) relation in addition to the local maps. -/
def reading (p : Nat.Primes) (w : EE.loc D p) : ℝ :=
  ordp D.Kt (sectPlace D.placeSect w)
    ((read D (fiberPlace D.Fmod w)) : Kv D (fiberPlace D.Fmod w))

theorem reading_eq (p : Nat.Primes) (w : EE.loc D p) :
    reading D p w = ordp D.Kt (sectPlace D.placeSect w) (D.qroot (sectPlace D.placeSect w)) := by
  exact congrArg (ordp D.Kt (sectPlace D.placeSect w)) (exact_root D (fiberPlace D.Fmod w))

def qAt (p : Nat.Primes) : ℝ :=
  2 * D.ℓ * Real.log p * ∑ w : EE.loc D p, weight D.Fmod (.finite p) w * reading D p w

def qSum : ℝ := ∑ q ∈ D.badChars.attach, qAt D ⟨q.val,D.badChars_prime _ q.property⟩

theorem q_exact : qSum D = D.qPilot.logQ := by
  have he (p : Nat.Primes) : qAt D p = (concreteVariantData D).logQAt p := by
    rw [qAt,D.logQAt_eq_sect]
    simp_rw [reading_eq D p]
  rw [qSum]
  simp_rw [he]
  rw [Finset.sum_attach D.badChars (fun q => (concreteVariantData D).logQAt q)]
  exact (concreteVariantData D).sum_logQAt (s := D.badChars)
    (fun w hw => D.bad_residueChar_mem _ (D.qPilot.mem_bad hw))

theorem target_from_reading :
    Corollary312Variant (concreteVariantData D) ↔ qSum D ≤ ceiling312 D := by
  rw [q_exact, target D 0,rest,conservation]

theorem conditional (h : qSum D ≤ Bridge19.limit D) :
    Corollary312Variant (concreteVariantData D) :=
  (target_from_reading D).mpr (h.trans (Bridge19.limit_le D))

end Iut.Sensor20
end

noncomputable section
namespace Iut.Sensor20
open NumberField Wall Multiradial Multiradial.Theater Multiradial.PrimeStrip
open scoped Classical

variable {K : Type} [NormedField K]
def column (m : ℕ) (r : Kˣ) (j : ℕ) : Set Kˣ :=
  {a | ∃ z : Kˣ, z^m = 1 ∧ ∃ n : ℕ, a = z * (r^(j^2))^n}
def joint (m : ℕ) (r : Kˣ) : Set (Kˣ × Kˣ) :=
  {a | ∃ z : Kˣ, z^m = 1 ∧ ∃ n : ℕ, a = (z*r^n,z*(r^n)^4)}

theorem column_sub (m : ℕ) (r η : Kˣ) (h : η^m = 1) (j : ℕ) :
    column m (η*r) j ⊆ column m r j := by
  rintro _ ⟨z,hz,n,rfl⟩
  refine ⟨z*(η^(j^2))^n,?_,n,?_⟩
  · rw [mul_pow,hz,one_mul,← pow_mul,mul_comm n, pow_mul,← pow_mul,mul_comm (j^2),
      pow_mul,h, one_pow,one_pow]
  · rw [mul_pow,mul_pow,mul_assoc]

theorem separate_columns (m : ℕ) (r η : Kˣ) (h : η^m = 1) (j : ℕ) :
    column m (η*r) j = column m r j := by
  apply Set.Subset.antisymm (column_sub m r η h j)
  simpa only [inv_mul_cancel_left] using
    column_sub m (η*r) η⁻¹ (by rw [inv_pow,h,inv_one]) j

theorem joint_read (m : ℕ) (hm : Nat.Coprime 3 m) (r : Kˣ) (hr : ‖(r:K)‖ < 1) :
    first (ray (joint m r)) = r := by
  have he : ray (joint m r) = Set.range (fun n : ℕ => r^n) := by
    ext x
    constructor
    · rintro ⟨ζ,hζ,n,h⟩
      have hh := Prod.mk.inj h
      have ha := hh.2.symm
      rw [hh.1] at ha
      have hh' := remove_phase hm hζ ha
      exact ⟨n,by rw [hh.1,hh',one_mul]⟩
    · rintro _ ⟨n,rfl⟩
      exact ⟨1,one_pow _,n,by simp⟩
  rw [he,read_pow _ (Or.inl hr)]

theorem joint_separates (m : ℕ) (hm : Nat.Coprime 3 m) (r η : Kˣ)
    (hr : ‖(r:K)‖ < 1) (hs : ‖((η*r:Kˣ):K)‖ < 1) (hne : η ≠ 1) :
    joint m (η*r) ≠ joint m r := by
  intro he
  have hh := joint_read m hm _ hs
  rw [he,joint_read m hm r hr] at hh
  exact hne (mul_right_cancel (hh.symm.trans (one_mul r).symm))
end Iut.Sensor20
end

#print axioms Iut.Sensor20.initial_pow
#print axioms Iut.Sensor20.read_pow
#print axioms Iut.Sensor20.remove_phase
#print axioms Iut.Sensor20.cop
#print axioms Iut.Sensor20.paired
#print axioms Iut.Sensor20.selected_ray
#print axioms Iut.Sensor20.exact_root
#print axioms Iut.Sensor20.mod_alg
#print axioms Iut.Sensor20.single_coordinate
#print axioms Iut.Sensor20.shifts_iff
#print axioms Iut.Sensor20.anchored_unique
#print axioms Iut.Sensor20.anchored_local
#print axioms Iut.Sensor20.hit_unique
#print axioms Iut.Sensor20.solve_iff
#print axioms Iut.Sensor20.reading_eq
#print axioms Iut.Sensor20.q_exact
#print axioms Iut.Sensor20.target_from_reading
#print axioms Iut.Sensor20.conditional
#print axioms Iut.Sensor20.column_sub
#print axioms Iut.Sensor20.separate_columns
#print axioms Iut.Sensor20.joint_read
#print axioms Iut.Sensor20.joint_separates
