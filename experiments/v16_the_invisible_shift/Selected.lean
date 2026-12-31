import Bridge
namespace Iut.Joint.Selected
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
def rows : ℕ := 5
def block : ℕ → List ℕ
  | 0 => [2, 3, 5, 6, 12, 13, 14, 15, 16]
  | 1 => [1, 4, 6, 7, 10, 12, 13, 14, 15]
  | 2 => [2, 6, 7, 8, 10, 12, 13, 15, 16]
  | 3 => [1, 2, 3, 4, 5, 11, 12, 13, 16]
  | 4 => [1, 3, 7, 8, 9, 10, 11, 14, 16]
  | _ => []

def weight (r p : ℕ) : ℤ :=
  ((block r).length : ℤ) - if p ∈ block r then 300 else 0

def shape : Rigid.Shape := fun _ r p => if p ∈ block r then block r else []

private theorem block_check :
    ∀ r : Fin rows, 0 ∉ block r ∧ (block r).Nodup ∧
      (∀ p ∈ block r, p < 17) ∧
      (∀ t : Fin rows, t.val ≠ r.val →
       Rigid.isum (weight r) (block r) < Rigid.isum (weight t) (block r)) := by
  decide +kernel

theorem cert : ∀ r, r < rows → shape 17 r 0 = [] ∧ ∀ p, p < 17 →
      Rigid.Safe shape 17 r p ∧
      (shape 17 r p ≠ [] → Rigid.Cheapest weight rows r (shape 17 r p)) := by
  intro r hr
  obtain ⟨hz, hn, hb, hc⟩ := block_check ⟨r,hr⟩
  change 0 ∉ block r at hz
  refine ⟨if_neg hz,?_⟩
  intro p _
  by_cases hp : p ∈ block r
  · rw [show shape 17 r p = block r from if_pos hp]
    refine ⟨?_,fun _ t ht nt => hc ⟨t,ht⟩ nt⟩
    unfold Rigid.Safe
    rw [show shape 17 r p = block r from if_pos hp]
    exact ⟨hn,Or.inr hp,fun q hq => ⟨hb q hq,if_pos hq⟩⟩
  · simp [Rigid.Safe,shape,hp]

theorem valid : Rigid.Valid shape 17 rows := Rigid.dual weight cert

theorem fixed (level : ℕ → ℕ) (hd : Function.Injective level)
    (X : ℕ → ℕ → ℝ) (name : ℕ → ℕ → ℕ)
    (inside : ∀ p, p < 17 → ∀ r, r < rows → name p r < rows)
    (inj : ∀ p, p < 17 → ∀ r t, r < rows → t < rows → name p r = name p t → r = t)
    (anchor : ∀ r, r < rows → ∀ p, p < 17 → shape 17 r p = [] → name p r = r)
    (readout : ∀ p, p < 17 → ∀ r, r < rows → Period (X p r) (level (name p r)))
    (co : ∀ r, r < rows → ∀ p, p < 17 → ∀ q ∈ shape 17 r p,
      ∃ E : InitialThetaData.{0}, Observed E (X p r) ∧ Observed E (X q r)) :
    ∀ p, p < 17 → ∀ r, r < rows → name p r = r :=
  assignment_rigid weight cert level hd X name inside inj anchor readout co
end Iut.Joint.Selected
#print axioms Iut.Joint.Selected.fixed
#print axioms Iut.BlindB.packet_minor
#print axioms Iut.BlindB.volume_bounds
