-- One interpretation. An element of U represents a set within the model.
namespace Spec
universe u v
abbrev Data (U : Type u) (n : Nat) := Fin (n+1) → U

structure Predicates (U : Type u) where
  objects : Nat
  arrows : Nat
  phi0 : Data U objects → Prop
  phi1 : Data U objects → Data U objects → Data U arrows → Prop

abbrev Predicates.Obj {U : Type u} (P : Predicates U) :=
  {x : Data U P.objects // P.phi0 x}
abbrev Predicates.Hom {U : Type u} (P : Predicates U) (x y : P.Obj) :=
  {f : Data U P.arrows // P.phi1 x.val y.val f}

def Unique {A : Type v} (p : A → Prop) : Prop :=
  ∃ a, p a ∧ ∀ b, p b → b = a

namespace Unique
variable {A : Type v} {p : A → Prop}
noncomputable def get (h : Unique p) : A := Classical.choose h
theorem spec (h : Unique p) : p h.get := (Classical.choose_spec h).1
theorem iff_eq (h : Unique p) (b : A) : p b ↔ b = h.get :=
  ⟨(Classical.choose_spec h).2 b, fun e => e.symm ▸ h.spec⟩
end Unique
end Spec
