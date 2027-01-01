import R06
namespace Spec
universe u v w t
variable {O : Type u} {H : O → O → Type v}
  {T : Type w} {J : T → T → Type t} {K : Cat H} {L : Cat J}

theorem Mutation.all_maps (M : Mutation K L) {x y : O} {a b : T}
    (i : M.psi0 x a) (j : M.psi0 y b) (f : H x y) (p : J a b) :
    M.psi1 i j f p ↔ HEq p (M.asFunctor.map f) := by
  have ha := (M.at_obj x a).mp i
  have hb := (M.at_obj y b).mp j
  subst a
  subst b
  exact (M.at_map f p).trans ⟨heq_of_eq, eq_of_heq⟩

namespace Functor
variable (F : Functor K L)
def graph : Mutation K L where
  psi0 x a := a = F.obj x
  objUnique x := ⟨_, rfl, fun _ h => h⟩
  psi1 _ _ f p := HEq p (F.map f)
  mapUnique i j f := by
    cases i
    cases j
    exact ⟨_, HEq.rfl, fun _ h => eq_of_heq h⟩
  id i := by
    cases i
    exact heq_of_eq (F.id _).symm
  comp := by
    intro x y z a b c i j k f g p q hp hq
    subst a
    subst b
    subst c
    apply heq_of_eq
    rw [eq_of_heq hp, eq_of_heq hq, F.comp]

theorem ext_map {G : Functor K L} (e : ∀ x, F.obj x = G.obj x)
    (m : ∀ {x y} (f : H x y), HEq (F.map f) (G.map f)) : F = G := by
  have E := funext e
  cases F with | mk a f _ _ =>
    cases G with | mk b g _ _ =>
      change a = b at E
      subst b
      have eqMaps : @f = @g := by
        funext x y h
        exact eq_of_heq (m h)
      cases eqMaps
      rfl

theorem round : F.graph.asFunctor = F := by
  apply ext_map
  · intro x
    exact (F.graph.objUnique x).spec
  · intro x y f
    exact (F.graph.mapUnique (F.graph.objUnique x).spec (F.graph.objUnique y).spec f).spec
end Functor
end Spec
