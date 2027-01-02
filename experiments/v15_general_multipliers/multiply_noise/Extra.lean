import No18
namespace Multiply.BinaryObstruction

private theorem atMostOne (f : R → Nat)
    (lo : ∀ a, 3 ≤ f a)
    (mass6 : f (0,0) + f (0,1) + f (1,0) + f (1,1) + f (2,0) + f (2,1) = 19) :
    ∃ a, ∀ r, f r ≤ if r = a then 4 else 3 := by
  have e : ∀ r : R, r = (0,0) ∨ r = (0,1) ∨ r = (1,0) ∨ r = (1,1) ∨ r = (2,0) ∨ r = (2,1) := by
    rintro ⟨c,x⟩; simp; omega
  have l₀ := lo (0,0)
  have l₁ := lo (0,1)
  have l₂ := lo (1,0)
  have l₃ := lo (1,1)
  have l₄ := lo (2,0)
  have l₅ := lo (2,1)
  have q : f (0,0) = 4 ∨ f (0,1) = 4 ∨ f (1,0) = 4 ∨ f (1,1) = 4 ∨
      f (2,0) = 4 ∨ f (2,1) = 4 := by omega
  rcases q with h|h|h|h|h|h
  · refine ⟨(0,0), fun r => ?_⟩
    rcases e r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) <;> omega
  · refine ⟨(0,1), fun r => ?_⟩
    rcases e r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) <;> omega
  · refine ⟨(1,0), fun r => ?_⟩
    rcases e r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) <;> omega
  · refine ⟨(1,1), fun r => ?_⟩
    rcases e r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) <;> omega
  · refine ⟨(2,0), fun r => ?_⟩
    rcases e r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) <;> omega
  · refine ⟨(2,1), fun r => ?_⟩
    rcases e r with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) <;> omega

theorem extra (w : W) (hw : w.length=19) (h : robust T 0 w 1) :
    ∃ a : R, ∀ r : R, (trace T 0 w).count r ≤ if r=a then 4 else 3 := by
  apply atMostOne
  · rintro ⟨c,x⟩;exact wideFreq (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) w 1 h c x
  · have q := (mass T w 0).trans hw
    let f := fun r : R => (trace T 0 w).count r
    change f (0,0) + (f (0,1)+0) + (f (1,0) + (f (1,1)+0) + (f (2,0) + (f (2,1)+0) + 0)) = 19 at q
    unfold f at q
    omega
end Multiply.BinaryObstruction
