import R03
namespace Spec
universe u v
variable {O : Type u} {H : O → O → Type v}

namespace Cat
variable (K : Cat H)
def graph : Product H where
  C f g a := a = K.mul f g
  unique f g := ⟨_, rfl, fun _ h => h⟩
  assoc f g h k := by
    simp only [exists_eq_left, K.assoc]

theorem units (x) : ∃ e, K.graph.UnitAt x e :=
  ⟨K.one x, fun f => (K.left f).symm, fun g => (K.right g).symm⟩

theorem ext_ops {L : Cat H}
    (m : ∀ {x y z} (f : H x y) (g : H y z), K.mul f g = L.mul f g)
    (e : ∀ x, K.one x = L.one x) : K = L := by
  have hm : @Cat.mul O H K = @Cat.mul O H L := by funext x y z f g; exact m f g
  have he : K.one = L.one := funext e
  cases K
  cases L
  cases hm
  cases he
  rfl

theorem round : K.graph.cat K.units = K := by
  apply Cat.ext_ops
  · intro x y z f g
    exact K.graph.holds f g
  · intro x
    exact (((K.graph.unit_unique x (K.units x)).iff_eq _).mp
      ⟨fun f => (K.left f).symm, fun f => (K.right f).symm⟩).symm
end Cat

theorem Product.round (P : Product H) (ex : ∀ x, ∃ e, P.UnitAt x e) :
    (P.cat ex).graph = P := by
  have h : @Product.C O H (P.cat ex).graph = @Product.C O H P := by
    funext x y z f g k
    exact propext ((P.unique f g).iff_eq k).symm
  generalize (P.cat ex).graph = Q at *
  cases P
  cases Q
  cases h
  rfl
end Spec
