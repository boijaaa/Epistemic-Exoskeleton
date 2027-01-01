import R09
namespace Spec
universe u
-- Objects on both sides remember the interpreted predicates of the species.
-- Only the way of presenting the arrows changes.
abbrev Arrows (U : Type u) (S T : Interpretation U) :=
  Mutation S.category T.category
abbrev Maps (U : Type u) (S T : Interpretation U) :=
  Functor S.category T.category

noncomputable def mapCat (U : Type u) : Cat (Maps U) where
  mul F G := F.compFun G
  one S := Functor.identity S.category
  assoc _ _ _ := rfl
  left _ := rfl
  right _ := rfl

noncomputable def mutCat (U : Type u) : Cat (Arrows U) where
  mul M N := M.thenM N
  one S := Mutation.identity S.category
  assoc M N P := by
    apply (Mutation.same _).mp
    dsimp only [Mutation.thenM]
    rw [Functor.round, Functor.round, Functor.round, Functor.round]
    rfl
  left M := by
    apply (Mutation.same _).mp
    dsimp only [Mutation.thenM, Mutation.identity]
    rw [Functor.round, Functor.round]
    rfl
  right M := by
    apply (Mutation.same _).mp
    dsimp only [Mutation.thenM, Mutation.identity]
    rw [Functor.round, Functor.round]
    rfl

noncomputable def compress (U : Type u) : Functor (mutCat U) (mapCat U) where
  obj S := S
  map M := M.asFunctor
  id S := (Functor.identity S.category).round
  comp M N := (M.asFunctor.compFun N.asFunctor).round

noncomputable def expand (U : Type u) : Functor (mapCat U) (mutCat U) where
  obj S := S
  map F := F.graph
  id _ := rfl
  comp F G := by
    change (F.compFun G).graph = (F.graph.asFunctor.compFun G.graph.asFunctor).graph
    rw [F.round, G.round]

theorem lossless (U : Type u) :
    (compress U).compFun (expand U) = Functor.identity (mutCat U) ∧
    (expand U).compFun (compress U) = Functor.identity (mapCat U) := by
  constructor
  · apply Functor.ext_map
    · intro S; rfl
    · intro S T M
      exact heq_of_eq M.round
  · apply Functor.ext_map
    · intro S; rfl
    · intro S T F
      exact heq_of_eq F.round
end Spec
