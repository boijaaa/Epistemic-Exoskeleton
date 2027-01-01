import R04
namespace IV
open Cat
universe u v w t
variable {C : Cat.{u,v}} {D : Cat.{w,t}}

structure Map (C : Cat.{u,v}) (D : Cat.{w,t}) where
  obj : C.Obj → D.Obj
  arr : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  unit : ∀ x, arr (C.id x) = D.id (obj x)
  comp : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z),
    arr (seq f g) = seq (arr f) (arr g)

-- Relational mutation data at a model. Ψ₁ is tested at the unique image endpoints.
structure Query (C : Cat.{u,v}) (D : Cat.{w,t}) where
  ψ₀ : C.Obj → D.Obj → Prop
  objOne : ∀ x, Single (ψ₀ x)
  ψ₁ : {x y : C.Obj} → C.Hom x y →
    D.Hom (objOne x).val (objOne y).val → Prop
  arrOne : ∀ {x y} (f : C.Hom x y), Single (ψ₁ f)
  unit : ∀ x, ψ₁ (C.id x) (D.id (objOne x).val)
  comp : ∀ {x y z} {f : C.Hom x y} {g : C.Hom y z} {h : C.Hom x z}
    {p q r}, C.Comp f g h → ψ₁ f p → ψ₁ g q → D.Comp p q r → ψ₁ h r

namespace Query
variable (Q : Query C D)

noncomputable def induced : Map C D where
  obj x := (Q.objOne x).val
  arr f := (Q.arrOne f).val
  unit x := ((Q.arrOne _).test _ |>.mp (Q.unit x)).symm
  comp f g := by
    apply Eq.symm
    apply ((Q.arrOne (seq f g)).test _).mp
    exact Q.comp ((graph f g _).mpr rfl) (Q.arrOne f).spec
      (Q.arrOne g).spec ((graph _ _ _).mpr rfl)

theorem objGraph (x : C.Obj) (p : D.Obj) : Q.ψ₀ x p ↔ p = Q.induced.obj x :=
  (Q.objOne x).test p

theorem arrGraph {x y : C.Obj} (f : C.Hom x y)
    (p : D.Hom (Q.induced.obj x) (Q.induced.obj y)) :
    Q.ψ₁ f p ↔ p = Q.induced.arr f := (Q.arrOne f).test p

end Query
end IV
