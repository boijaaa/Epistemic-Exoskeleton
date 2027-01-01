import R08
namespace Spec
universe u v w t r s
variable {O : Type u} {H : O → O → Type v}
  {T : Type w} {J : T → T → Type t} {B : Type r} {D : B → B → Type s}
  {K : Cat H} {L : Cat J} {R : Cat D}
namespace Functor
def identity (K : Cat H) : Functor K K where
  obj x := x
  map f := f
  id _ := rfl
  comp _ _ := rfl

def compFun (F : Functor K L) (G : Functor L R) : Functor K R where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  id x := by dsimp; rw [F.id, G.id]
  comp f g := by dsimp; rw [F.comp, G.comp]
end Functor

namespace Mutation
variable (M : Mutation K L) (N : Mutation L R)
def identity (K : Cat H) : Mutation K K := (Functor.identity K).graph
noncomputable def thenM : Mutation K R :=
  (M.asFunctor.compFun N.asFunctor).graph

theorem objects (x : O) (c : B) :
    (M.thenM N).psi0 x c ↔ ∃ a, M.psi0 x a ∧ N.psi0 a c := by
  constructor
  · intro h
    exact ⟨_, (M.objUnique x).spec, (N.at_obj _ c).mpr h⟩
  · rintro ⟨a, i, j⟩
    have e := (M.at_obj x a).mp i
    subst a
    exact (N.at_obj _ _).mp j

theorem arrows {x y c d} (i : (M.thenM N).psi0 x c) (j : (M.thenM N).psi0 y d)
    (f : H x y) (r : D c d) :
    (M.thenM N).psi1 i j f r ↔
      ∃ a b, ∃ (u : M.psi0 x a) (v : M.psi0 y b) (p : J a b)
        (k : N.psi0 a c) (l : N.psi0 b d),
        M.psi1 u v f p ∧ N.psi1 k l p r := by
  constructor
  · intro h
    let u := (M.objUnique x).spec
    let v := (M.objUnique y).spec
    have k := (N.at_obj (M.asFunctor.obj x) c).mpr i
    have l := (N.at_obj (M.asFunctor.obj y) d).mpr j
    exact ⟨_, _, u, v, M.asFunctor.map f, k, l, (M.mapUnique u v f).spec,
      (N.all_maps k l _ _).mpr h⟩
  · rintro ⟨a, b, u, v, p, k, l, hp, hr⟩
    have ea := (M.at_obj x a).mp u
    have eb := (M.at_obj y b).mp v
    subst a
    subst b
    have ep := eq_of_heq ((M.all_maps u v f p).mp hp)
    subst p
    exact (N.all_maps k l _ _).mp hr
end Mutation
end Spec
