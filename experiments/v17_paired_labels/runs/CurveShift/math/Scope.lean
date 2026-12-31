import Realize
import Reduction
import Balance

noncomputable section
namespace Iut.Scope17
open NumberField Wall WallEquiv Joint Source17
open scoped Classical
variable (D : InitialThetaData.{0})
abbrev Selected := ↥D.qPilot.badFinset
def order (w : Selected D) := D.qOrder w.val (D.qPilot.mem_bad w.property)
def step (w : Selected D) := 2 * D.ℓ * ramIdx D.F w.val
def moved (w : Selected D) (k : ℕ) := order D w + step D w * k

theorem step_pos (w : Selected D) : 0 < step D w :=
  Nat.mul_pos (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos) (ramIdx_pos' _)

theorem six (w : Selected D) : 6 ∣ order D w :=
  D.six_dvd_qOrder17 _ _

/-- Keeping the field, the curve and the place fixes the Tate order. -/
theorem rigid (w : Selected D) (k : ℕ)
    (h : HasMultiplicativeReductionAt D.E w.val)
    (he : qOrderAt D.E h = moved D w k) : k = 0 := by
  change order D w = order D w + step D w * k at he
  exact (Nat.mul_eq_zero.mp (show step D w * k = 0 by omega)).resolve_left
    (step_pos D w).ne'

/-- This is an iff for the divisibility test alone. -/
theorem shift_test (w : Selected D) (k : ℕ) :
    6 ∣ moved D w k ↔ 3 ∣ ramIdx D.F w.val * k := by
  have hl : ¬ 3 ∣ D.ℓ := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three D.prime.ℓ_prime).mp h
    have := D.prime.five_le
    omega
  rw [moved, Nat.dvd_add_right (six D w), step, mul_assoc 2, mul_assoc 2,
    show 6 = 2*3 by rfl, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),mul_assoc]
  exact ⟨fun h => (Nat.prime_three.dvd_mul.mp h).resolve_left hl,fun h => dvd_mul_of_dvd_right h _⟩

theorem unit_step (w : Selected D) : 6 ∣ moved D w 1 ↔ 3 ∣ ramIdx D.F w.val := by
  rw [shift_test,mul_one]

theorem allowed_triples (w : Selected D) (k : ℕ) :
    6 ∣ moved D w (3*k) ∧ Nat.Coprime D.ℓ (moved D w (3*k)) := by
  constructor
  · rw [shift_test]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · have hd : D.ℓ ∣ step D w * (3*k) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    unfold moved
    rw [Nat.coprime_add_iff_left hd]
    exact D.coprime_qOrder _ _

/-- The old and new order arrays can both be realized in the larger
class of semistable curves. No new InitialThetaData is constructed. -/
theorem alternative (k : Selected D → ℕ) :
    ∃ (E : WeierstrassCurve D.F) (_ : E.IsElliptic),
      (∀ v : FinitePlace D.F, HasStableReductionAt E v) ∧
      ∀ w : Selected D, ∃ h : HasMultiplicativeReductionAt E w.val,
        qOrderAt E h = moved D w (k w) := by
  apply Realize.simultaneous D.qPilot.badFinset D.badFinset_nonempty
  intro w
  exact Nat.add_pos_left (D.qOrder_pos _ _) _

theorem equal_shifts {u v : Selected D} {w : FinitePlace D.Fmod}
    (hu : FinitePlace.LiesOver u.val w) (hv : FinitePlace.LiesOver v.val w)
    {a b : ℕ} (h : moved D u a = moved D v b) : a = b := by
  haveI : IsGalois D.Fmod D.F := D.prime.galois_deg_prime.1
  have ho : order D u = order D v := D.qOrder_conjugate17 _ _ hu hv
  have hs : step D u = step D v := by unfold step; rw [ramIdx_eq_of_liesOver hu hv]
  rw [moved,moved,ho,hs] at h
  exact Nat.eq_of_mul_eq_mul_left (step_pos D v) (Nat.add_left_cancel h)
end Iut.Scope17
end
#print axioms Iut.InitialThetaData.six_dvd_qOrder17
#print axioms Iut.Scope17.rigid
#print axioms Iut.Scope17.shift_test
#print axioms Iut.Scope17.allowed_triples
#print axioms Iut.Scope17.alternative
#print axioms Iut.Scope17.equal_shifts
#print axioms Iut.Source17.conservation
#print axioms Iut.Source17.variant_of_caps
