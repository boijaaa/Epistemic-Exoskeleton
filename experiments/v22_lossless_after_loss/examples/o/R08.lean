import R07
namespace IV
variable {M : Models} {N : Nest M}
variable {A B C : SectionType N}

abbrev Action (A B : SectionType N) := ∀ i, A.fiber i → B.fiber i

def Stable (F : Action A B) : Prop :=
  ∀ {i j} (e : N.Edge i j) {x y}, A.same e x y → B.same e (F i x) (F j y)

theorem Stable.chain {F : Action A B} {G : Action B C} (h : Stable F) (k : Stable G) :
    Stable (A := A) (B := C) (fun i x => G i (F i x)) :=
  fun {_ _} e {_ _} p => k e (h e p)

namespace Description
variable (d : Description A) (F : Action A B)

def image : Description B where
  test i y := ∃ x, d.test i x ∧ F i x = y
  one i := by
    refine ⟨F i (d.pick i), ⟨_, (d.one i).spec, rfl⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact congrArg (F i) ((d.one i).unique hx (d.one i).spec)

theorem image_pick (i : M.Index) : (d.image F).pick i = F i (d.pick i) :=
  ((d.image F).one i).unique ((d.image F).one i).spec ⟨_, (d.one i).spec, rfl⟩

theorem transfer (hd : d.ModelFree) (hf : Stable F) : (d.image F).ModelFree := by
  intro i j e
  rw [image_pick, image_pick]
  exact hf e (hd e)
end Description

namespace Mutation
variable {S T : Species M} (L : Mutation S T) (N : Nest M)

def onObj : Action (objects S N) (objects T N) := fun i x => (L i).obj x
def onArr : Action (arrows S N) (arrows T N) :=
  fun i f => ⟨(L i).obj f.src, (L i).obj f.tgt, (L i).arr f.hom⟩

end Mutation
end IV
