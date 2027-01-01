import R05
namespace Spec
universe u v w t
variable {O : Type u} {H : O → O → Type v}
  {T : Type w} {J : T → T → Type t}

structure Functor (K : Cat H) (L : Cat J) where
  obj : O → T
  map : {x y : O} → H x y → J (obj x) (obj y)
  id : ∀ x, map (K.one x) = L.one (obj x)
  comp : ∀ {x y z} (f : H x y) (g : H y z),
    map (K.mul f g) = L.mul (map f) (map g)

-- Psi1 is interpreted only at admissible output endpoints.
structure Mutation (K : Cat H) (L : Cat J) where
  psi0 : O → T → Prop
  objUnique : ∀ x, Unique (psi0 x)
  psi1 : {x y : O} → {a b : T} → psi0 x a → psi0 y b → H x y → J a b → Prop
  mapUnique : ∀ {x y a b} (i : psi0 x a) (j : psi0 y b) (f : H x y),
    Unique (psi1 i j f)
  id : ∀ {x a} (i : psi0 x a), psi1 i i (K.one x) (L.one a)
  comp : ∀ {x y z a b c} {i : psi0 x a} {j : psi0 y b} {k : psi0 z c}
    {f : H x y} {g : H y z} {p : J a b} {q : J b c},
    psi1 i j f p → psi1 j k g q → psi1 i k (K.mul f g) (L.mul p q)

namespace Mutation
variable {K : Cat H} {L : Cat J} (M : Mutation K L)
noncomputable def asFunctor : Functor K L where
  obj x := (M.objUnique x).get
  map {x y} f := (M.mapUnique (M.objUnique x).spec (M.objUnique y).spec f).get
  id x := (((M.mapUnique _ _ _).iff_eq _).mp (M.id (M.objUnique x).spec)).symm
  comp {x y z} f g := by
    let i := (M.objUnique x).spec
    let j := (M.objUnique y).spec
    let k := (M.objUnique z).spec
    exact (((M.mapUnique i k _).iff_eq _).mp
      (M.comp (M.mapUnique i j f).spec (M.mapUnique j k g).spec)).symm

theorem at_obj (x : O) (a : T) : M.psi0 x a ↔ a = M.asFunctor.obj x :=
  (M.objUnique x).iff_eq a
theorem at_map {x y} (f : H x y) (p : J (M.asFunctor.obj x) (M.asFunctor.obj y)) :
    M.psi1 (M.objUnique x).spec (M.objUnique y).spec f p ↔ p = M.asFunctor.map f :=
  (M.mapUnique _ _ _).iff_eq p
end Mutation
end Spec
