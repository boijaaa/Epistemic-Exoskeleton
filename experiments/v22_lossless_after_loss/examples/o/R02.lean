import R01
namespace IV
universe u v

variable {α : Sort u} {R : α → Prop}

noncomputable def Single.val (h : Single R) : α := Classical.choose h

theorem Single.spec (h : Single R) : R h.val :=
  (Classical.choose_spec h).1

theorem Single.test (h : Single R) (b : α) : R b ↔ b = h.val :=
  ⟨fun hb => h.unique hb h.spec, fun hb => hb.symm ▸ h.spec⟩

-- Category at one model. Composites take arguments in path order.
structure Cat extends Data.{u,v} where
  law : toData.Laws

namespace Cat
variable {C : Cat} {x y z w : C.Obj}

noncomputable def seq (f : C.Hom x y) (g : C.Hom y z) : C.Hom x z :=
  (C.law.total f g).val

noncomputable def id (C : Cat) (x : C.Obj) : C.Hom x x :=
  (C.law.singleUnit x).val

theorem graph (f : C.Hom x y) (g : C.Hom y z) (p : C.Hom x z) :
    C.Comp f g p ↔ p = seq f g := (C.law.total f g).test p

theorem unitGraph (e : C.Hom x x) :
    C.toData.UnitAt e ↔ e = C.id x := (C.law.singleUnit x).test e

@[simp] theorem left (f : C.Hom x y) : seq (C.id x) f = f :=
  ((graph _ _ _).mp ((C.law.singleUnit x).spec.1 f)).symm

@[simp] theorem right (f : C.Hom x y) : seq f (C.id y) = f :=
  ((graph _ _ _).mp ((C.law.singleUnit y).spec.2 f)).symm

theorem assoc (f : C.Hom x y) (g : C.Hom y z) (h : C.Hom z w) :
    seq (seq f g) h = seq f (seq g h) :=
  C.law.assoc (C.law.total f g).spec (C.law.total g h).spec
    (C.law.total _ _).spec (C.law.total _ _).spec

end Cat
end IV
