import R08
namespace IV
variable {M : Models} {N : Nest M}
variable {A B : SectionType N}

namespace Description

-- Equality descriptions in this semantic language.
def point (x : ∀ i, A.fiber i) : Description A where
  test i a := a = x i
  one i := ⟨x i, rfl, fun _ h => h⟩

theorem point_pick (x : ∀ i, A.fiber i) (i : M.Index) :
    (point (A := A) x).pick i = x i := ((point (A := A) x).one i).spec

theorem failure (d : Description A) (F : Action A B) :
    ¬ (d.image F).ModelFree ↔
      ∃ i j, ∃ e : N.Edge i j, ¬ B.same e (F i (d.pick i)) (F j (d.pick j)) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro i j e
    rw [image_pick, image_pick]
    exact Classical.byContradiction fun bad => no ⟨i, j, e, bad⟩
  · rintro ⟨i, j, e, bad⟩ h
    have match' := h e
    rw [image_pick, image_pick] at match'
    exact bad match'

end Description

def Extendable (A : SectionType N) : Prop :=
  ∀ {i j} (e : N.Edge i j) {x y}, A.same e x y →
    ∃ d : Description A, d.ModelFree ∧ d.pick i = x ∧ d.pick j = y

theorem transfer_iff (F : Action A B) (cover : Extendable A) :
    (∀ d : Description A, d.ModelFree → (d.image F).ModelFree) ↔ Stable F := by
  constructor
  · intro h i j e x y p
    obtain ⟨d, hd, hx, hy⟩ := cover e p
    have out := h d hd e
    rw [Description.image_pick, Description.image_pick, hx, hy] at out
    exact out
  · exact fun hf d hd => d.transfer F hd hf

end IV
