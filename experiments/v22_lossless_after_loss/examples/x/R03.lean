import R02
namespace Spec
universe u v
structure Cat {O : Type u} (H : O → O → Type v) where
  mul : {x y z : O} → H x y → H y z → H x z
  one : (x : O) → H x x
  assoc : ∀ {x y z w} (f : H x y) (g : H y z) (h : H z w),
    mul (mul f g) h = mul f (mul g h)
  left : ∀ {x y} (f : H x y), mul (one x) f = f
  right : ∀ {x y} (f : H x y), mul f (one y) = f

namespace Product
variable {O : Type u} {H : O → O → Type v} (P : Product H)
noncomputable def comp {x y z} (f : H x y) (g : H y z) :=
  (P.unique f g).get
theorem holds {x y z} (f : H x y) (g : H y z) :
    P.C f g (P.comp f g) := (P.unique f g).spec
theorem assoc_comp {x y z w} (f : H x y) (g : H y z) (h : H z w) :
    P.comp (P.comp f g) h = P.comp f (P.comp g h) := by
  obtain ⟨b, hgh, hb⟩ := (P.assoc f g h _).mp
    ⟨_, P.holds f g, P.holds _ h⟩
  have e : b = P.comp g h := ((P.unique g h).iff_eq _).mp hgh
  subst b
  exact ((P.unique f (P.comp g h)).iff_eq _).mp hb

variable (ex : ∀ x, ∃ e, P.UnitAt x e)
noncomputable def cat : Cat H where
  mul := P.comp
  one x := (P.unit_unique x (ex x)).get
  assoc := P.assoc_comp
  left {x _} f :=
    (((P.unique _ f).iff_eq _).mp ((P.unit_unique x (ex x)).spec.1 f)).symm
  right {_ y} f :=
    (((P.unique f _).iff_eq _).mp ((P.unit_unique y (ex y)).spec.2 f)).symm
end Product
noncomputable def Interpretation.category {U : Type u} (S : Interpretation U) :
    Cat S.toPredicates.Hom := S.prod.cat S.unitEx
end Spec
