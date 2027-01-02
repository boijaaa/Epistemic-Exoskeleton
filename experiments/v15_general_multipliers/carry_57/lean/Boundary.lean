import Pure

/-! Lower bounds for one output-only teaching example. No assumptions about witnesses. -/
namespace Boundary
open Multiplication BoundaryBridge BoundaryArithmetic
variable {b m k : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
  {R : List (Fin m × Fin b)} {S : List (Fin m)}

theorem inequality (hg : Groups f R) (hR : RigidNames p0 f) (hs : S.Nodup)
    (hk : 1 ≤ k) (hb : k ≤ b) (hl : S.length = 2*k)
    (pin : Fin m × Fin b → Bool) (r0 : Fin m) (U : List (Fin b))
    (hp : ∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true) (hu : U.Nodup)
    (hsz : ∀ ρ ∈ restricted R S, pin ρ = true →
        2 ≤ ((cells f ρ).filter fun p => decide (p ∉ U)).length) :
    3*(restricted R S).length + U.length ≤
      2*k*b + limit b k + b + (((restricted R S).filter fun ρ =>
        pin ρ && decide (((cells f ρ).filter fun p => decide (p ∉ U)).length = 2))).length := by
  let L := restricted R S
  let c := fun ρ : Fin m × Fin b => if pin ρ then [ρ.1] else S
  let bad := fun ρ => pin ρ && decide (((cells f ρ).filter fun p => decide (p ∉ U)).length = 2)
  obtain ⟨A,inst,θ,hθ,hn⟩ := witness hg hR hs r0 hp
  have hc : ∀ x ∈ L, ∀ v ∈ c x, v ∈ S := by
    intro x hx v hv; unfold c at hv; split at hv
    · rw [List.mem_singleton.mp hv]; exact of_decide_eq_true (List.mem_filter.mp hx).2
    · exact hv
  have ho : ∀ p ∈ U, S.length ≤ occ L (cells f) p :=
    fun p _ => Nat.le_of_eq (hits hg S hs p).symm
  obtain ⟨d,hd,hm,hkeep⟩ := delete_many θ hθ c (cells f) S (by omega) L
    (hg.nodup.sublist (List.filter_sublist _))
    (fun _ _ => (digits_nodup b).sublist (List.filter_sublist _)) hc U hu ho hn
  have hsz' : ∀ x ∈ L, pin x = true → 2 ≤ (d x).length ∧ ((d x).length = 2 → bad x = true) := by
    intro x hx hpin
    have hi := hsz x hx hpin
    have hj := hkeep x hx
    exact ⟨Nat.le_trans hi hj,fun he => Bool.and_eq_true_iff.mpr
      ⟨hpin,decide_eq_true (Nat.le_antisymm (Nat.le_trans hj (Nat.le_of_eq he)) hi)⟩⟩
  have h := cost hθ hl (digits b) (by rw [digits_length];exact hb) (mem_digits b) L c d pin bad
    (fun x _ h => if_neg (by simp [h])) hsz' hd
  rw [digits_length] at h
  rw [show mass L (cells f) = S.length*b from total hg S hs,hl] at hm
  change 3*L.length + U.length ≤ 2*k*b + limit b k + b + (L.filter bad).length
  omega

theorem even_cap (hm : 2 ≤ m) (hb : 3 ≤ b) (hmb : m ≤ b) : EvenCap b m (E b (m/2)) := by
  intro p f R hg hR S hs hl
  have h3 := pure_three hb hg hR
  let k := m/2
  have hk : 1 ≤ k := by unfold k;omega
  have hkb : k ≤ b := by unfold k;omega
  have hlt : k*(k-1)/2 ≤ k*b := by
    have := Nat.mul_le_mul_left k (show k-1 ≤ b by omega);omega
  change S.length = 2*k at hl
  change (restricted R S).length ≤ E b k
  unfold E
  by_cases ht : (b = 41 ∨ b = 42) ∧ k = 20
  · obtain ⟨pin,r,U,hp,hu,hsz,hn⟩ := pins20 ht.1 hg hR hs (by omega) h3
    have hh := inequality hg hR hs hk hkb hl pin r U hp hu hsz
    unfold limit at hh
    split <;> first | omega | (split <;> omega)
  · obtain ⟨pin,r,hp,hsz,hn⟩ := pins hb hg hR hs (by omega) h3
    have keep : ∀ l : List (Fin b), (l.filter fun p => decide (p ∉ ([] : List (Fin b)))) = l :=
      fun l => List.filter_eq_self.mpr (by simp)
    have hh := inequality hg hR hs hk hkb hl pin r [] hp (by simp) (by simpa only [keep] using hsz)
    simp only [keep,
      List.length_nil,Nat.add_zero,limit] at hh
    split <;> first | omega | (split <;> omega)

def groupCap (b m : Nat) :=
  if m%2 = 0 then E b (m/2) else m*E b (m/2)/(m-1)

def lower (b m : Nat) :=
  max (Parity.lower b m (Parity.index m)) (1 + 2*m*b - groupCap b m)

theorem general (hm : 2 ≤ m) (hb : m < b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ w) :
    1+2*m*b - groupCap b m ≤ w.length := by
  obtain ⟨G,hG,hL⟩ := BoundaryBridge.extract hm (by omega) (even_cap hm (by omega) (by omega)) w hw
  have hh : G ≤ groupCap b m := by
    unfold groupCap
    split
    · split at hG <;> first | assumption | contradiction
    · apply (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr; rw [Nat.mul_comm]
      split at hG <;> first | assumption | contradiction
  omega

theorem strict_diagonal (hb : 41 ≤ b) (hm : m = b-1) (w : List (Fin b))
    (hw : EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ w) :
    Parity.lower b m (Parity.index m) < w.length :=
  strict_of_evenCap hb hm (even_cap (by omega) (by omega) (by omega)) w hw

theorem base41 (w : List (Fin 41))
    (hw : EnoughByAnswer (times 41 40 (by decide) (by decide)) ⟨0,by decide⟩ w) : 2511 ≤ w.length :=
  general (by decide) (by decide) w hw

theorem base42_even (w : List (Fin 42))
    (hw : EnoughByAnswer (times 42 40 (by decide) (by decide)) ⟨0,by decide⟩ w) : 2571 ≤ w.length :=
  general (by decide) (by decide) w hw

theorem base42 (w : List (Fin 42))
    (hw : EnoughByAnswer (times 42 41 (by decide) (by decide)) ⟨0,by decide⟩ w) : 2636 ≤ w.length :=
  general (by decide) (by decide) w hw
#print axioms strict_diagonal
#print axioms general
#print axioms base41
#print axioms base42_even
#print axioms base42
end Boundary

namespace Boundary
open Multiplication
theorem combined {b m : Nat} (hm : 2 ≤ m) (hb : m < b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ w) :
    lower b m ≤ w.length := by
  have h := (Parity.best hm (by omega) w hw).1
  have h' := general hm hb w hw
  unfold lower; omega
#print axioms combined
end Boundary
