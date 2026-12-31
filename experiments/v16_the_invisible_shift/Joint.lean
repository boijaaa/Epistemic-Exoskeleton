import ClockTheta
/-! Common denominator read from the normalized local Ind2 gain. -/
noncomputable section
namespace Iut.Joint
open NumberField Wall WallEquiv LocalTheory

def Clears (x : ℝ) (k : ℕ) : Prop := ∃ z : ℤ, (k:ℝ) * x = z
def Period (x : ℝ) (l : ℕ) : Prop := 0 < l ∧ ∀ k : ℕ, Clears x k ↔ l ∣ k

theorem unique_level {x : ℝ} {a b : ℕ} (ha : Period x a) (hb : Period x b) : a = b :=
  Nat.dvd_antisymm ((ha.2 b).mp ((hb.2 b).mpr (dvd_refl _)))
    ((hb.2 a).mp ((ha.2 a).mpr (dvd_refl _)))

theorem rational_period {L a : ℕ} (hl : Nat.Prime L) (hc : ¬ L ∣ a) (z : ℤ) :
    Period ((a:ℝ)/L - (z:ℝ)) L := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast hl.ne_zero
  refine ⟨hl.pos, ?_⟩
  intro k
  constructor
  · rintro ⟨m,hm⟩
    have he : (k:ℝ)*a = (L:ℝ)*((m:ℝ)+k*z) := by
      rw [mul_sub, ← mul_div_assoc, sub_eq_iff_eq_add, div_eq_iff hL] at hm
      rw [hm,mul_comm]
    have hd : (L:ℤ) ∣ (k:ℤ)*a := by
      refine ⟨m + k*z, ?_⟩
      exact_mod_cast he
    have dk : L ∣ k*a := by exact_mod_cast hd
    exact (hl.dvd_mul.mp dk).resolve_right hc
  · rintro ⟨b,rfl⟩
    refine ⟨(b:ℤ)*a - (L:ℤ)*b*z,?_⟩
    push_cast
    field_simp

variable (D : InitialThetaData.{0})
def signal (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p) (v : FinitePlace D.F) : ℝ :=
  2 * (ramIdx D.F v:ℝ) * (rootRate D i p w - (rootDepth D i p w:ℝ))

theorem signal_period (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver (sectPlace D.placeSect w) v) :
    Period (signal D i p w v) D.ℓ := by
  let z : ℤ := 2 * (ramIdx D.F v:ℤ) * rootDepth D i p w
  have he : (ramIdx D.F v:ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' v).ne'
  have hl : (D.ℓ:ℝ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
  have e : signal D i p w v =
      (((i.val+1)^2 * D.qOrder v hv : ℕ):ℝ) / D.ℓ - (z:ℝ) := by
    rw [signal, EE.rate_eq D i p w v hv h]
    unfold EE.den z
    push_cast
    field_simp
  rw [e]
  exact rational_period D.prime.ℓ_prime (BlindDirect.level_not_dvd D i v hv) z

theorem period_from_lattice (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → EE.loc D p)
    (v : FinitePlace D.F) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (h : FinitePlace.LiesOver
       (sectPlace D.placeSect (c (InitialThetaData.distinguished (nC D) i))) v) :
    Period (2 * (ramIdx D.F v:ℝ) * (ind2Term D i p c / Real.log p)) D.ℓ := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  rw [ind2Term_exact,mul_div_cancel_right₀ _ hp]
  exact signal_period D i p _ v hv h

def Observed (x : ℝ) : Prop :=
  ∃ (i : Fin (nC D)) (p : Nat.Primes) (w : EE.loc D p) (v : FinitePlace D.F),
    v ∈ badPlacesOver D.F D.E D.VBad ∧
    FinitePlace.LiesOver (sectPlace D.placeSect w) v ∧ x = signal D i p w v

theorem common {x : ℝ} (hx : Observed D x) : Period x D.ℓ := by
  obtain ⟨i,p,w,v,hv,h,rfl⟩ := hx
  exact signal_period D i p w v hv h

theorem incompatible {x y : ℝ} {l m : ℕ} (hx : Period x l) (hy : Period y m)
    (hd : l ≠ m) : ¬ ∃ E : InitialThetaData.{0}, Observed E x ∧ Observed E y := by
  rintro ⟨E,h1,h2⟩
  exact hd ((unique_level hx (common E h1)).trans (unique_level (common E h2) hy))

/-- Pairwise testing certifies agreement of this readout only. -/
theorem from_pairs {ι : Type} [Nonempty ι] (x : ι → ℝ)
    (h : ∀ i j, ∃ E : InitialThetaData.{0}, Observed E (x i) ∧ Observed E (x j)) :
    ∃ l : ℕ, ∀ i, Period (x i) l := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨E,ha,_⟩ := h a a
  refine ⟨E.ℓ, fun i => ?_⟩
  obtain ⟨F,hf,hi⟩ := h a i
  rw [unique_level (common E ha) (common F hf)]
  exact common F hi
end Iut.Joint
end
