import R05
namespace IV
open Cat

namespace Map
variable {C D E F : Cat}

def identity (C : Cat) : Map C C where
  obj x := x
  arr f := f
  unit _ := rfl
  comp _ _ := rfl

def thenMap (A : Map C D) (B : Map D E) : Map C E where
  obj x := B.obj (A.obj x)
  arr f := B.arr (A.arr f)
  unit x := by simp only [A.unit, B.unit]
  comp f g := (congrArg B.arr (A.comp f g)).trans (B.comp _ _)

theorem inverse (A : Map C D) {x y : C.Obj} {f : C.Hom x y} {g : C.Hom y x}
    (h : Inverse f g) : Inverse (A.arr f) (A.arr g) := by
  constructor
  · rw [← A.comp, h.1, A.unit]
  · rw [← A.comp, h.2, A.unit]

theorem iso (A : Map C D) {x y : C.Obj} {f : C.Hom x y}
    (h : Iso f) : Iso (A.arr f) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨A.arr g, A.inverse hg⟩

theorem assoc (A : Map C D) (B : Map D E) (H : Map E F) :
    (A.thenMap B).thenMap H = A.thenMap (B.thenMap H) := rfl
end Map

variable {M : Models} {S T U V : Species M}
abbrev Mutation (S T : Species M) := ∀ i, Map (S.cat i) (T.cat i)

namespace Mutation
noncomputable def interpret (Q : ∀ i, Query (S.cat i) (T.cat i)) : Mutation S T :=
  fun i => (Q i).induced

def ident (S : Species M) : Mutation S S := fun i => Map.identity (S.cat i)
def chain (A : Mutation S T) (B : Mutation T U) : Mutation S U :=
  fun i => (A i).thenMap (B i)

theorem left (A : Mutation S T) : chain (ident S) A = A := rfl
theorem right (A : Mutation S T) : chain A (ident T) = A := rfl
theorem assoc (A : Mutation S T) (B : Mutation T U) (H : Mutation U V) :
    chain (chain A B) H = chain A (chain B H) := rfl
end Mutation
end IV
