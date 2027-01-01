import R01
namespace Spec
universe u v
-- Arguments throughout use travel order, C f g k means k = g ∘ f.
structure Product {O : Type u} (H : O → O → Type v) where
  C : {x y z : O} → H x y → H y z → H x z → Prop
  unique : ∀ {x y z} (f : H x y) (g : H y z), Unique (C f g)
  assoc : ∀ {x y z w} (f : H x y) (g : H y z) (h : H z w) (k : H x w),
    (∃ a, C f g a ∧ C a h k) ↔ (∃ b, C g h b ∧ C f b k)

namespace Product
variable {O : Type u} {H : O → O → Type v} (P : Product H)
def UnitAt (x : O) (e : H x x) : Prop :=
  (∀ {y} (f : H x y), P.C e f f) ∧ (∀ {y} (g : H y x), P.C g e g)

theorem unit_unique (x : O) (ex : ∃ e, P.UnitAt x e) :
    Unique (P.UnitAt x) := by
  obtain ⟨e, he⟩ := ex
  refine ⟨e, he, ?_⟩
  intro d hd
  have hu := P.unique e d
  exact ((hu.iff_eq d).mp (he.1 d)).trans ((hu.iff_eq e).mp (hd.2 e)).symm
end Product

structure Interpretation (U : Type u) extends Predicates U where
  prod : Product toPredicates.Hom
  unitEx : ∀ x, ∃ e, prod.UnitAt x e
end Spec
