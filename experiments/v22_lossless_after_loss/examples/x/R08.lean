import R07
namespace Spec
universe u v w t
variable {O : Type u} {H : O → O → Type v}
  {T : Type w} {J : T → T → Type t} {K : Cat H} {L : Cat J}
namespace Mutation
variable (M : Mutation K L)

theorem ext_rel {N : Mutation K L}
    (o : ∀ x a, M.psi0 x a ↔ N.psi0 x a)
    (m : ∀ {x y a b} (i : M.psi0 x a) (j : M.psi0 y b)
          (u : N.psi0 x a) (v : N.psi0 y b) (f : H x y) (p : J a b),
          M.psi1 i j f p ↔ N.psi1 u v f p) : M = N := by
  have eo : M.psi0 = N.psi0 := by
    funext x a
    exact propext (o x a)
  cases M with | mk a _ b _ _ _ =>
    cases N with | mk c _ d _ _ _ =>
      change a = c at eo
      subst c
      have em : @b = @d := by
        funext x y s t i j f p
        exact propext (m i j i j f p)
      cases em
      rfl

theorem round : M.asFunctor.graph = M := by
  apply ext_rel
  · intro x a
    exact (M.at_obj x a).symm
  · intro x y a b _ _ i j f p
    exact (M.all_maps i j f p).symm

theorem same {N : Mutation K L} : M.asFunctor = N.asFunctor ↔ M = N := by
  constructor
  · intro h
    exact M.round.symm.trans ((congrArg Functor.graph h).trans N.round)
  · exact congrArg asFunctor

theorem iso_at {x y a b} {i : M.psi0 x a} {j : M.psi0 y b}
    {f : H x y} {p : J a b} (hp : M.psi1 i j f p) (hf : K.Iso f) : L.Iso p := by
  obtain ⟨g, hg, hg'⟩ := hf
  let q := (M.mapUnique j i g).get
  have hq : M.psi1 j i g q := (M.mapUnique j i g).spec
  refine ⟨q, ?_, ?_⟩
  · have e := M.comp hp hq
    rw [hg] at e
    exact ((M.mapUnique i i _).iff_eq _).mp e |>.trans
      (((M.mapUnique i i _).iff_eq _).mp (M.id i)).symm
  · have e := M.comp hq hp
    rw [hg'] at e
    exact ((M.mapUnique j j _).iff_eq _).mp e |>.trans
      (((M.mapUnique j j _).iff_eq _).mp (M.id j)).symm
end Mutation
end Spec
