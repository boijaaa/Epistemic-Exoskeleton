import R09
namespace IV.Example

-- Two semantic indices with the same two set labels, one forward comparison.
def M : Models where
  Index := Bool
  SetOf _ := Bool
  represented _ _ _ := True

def N : Nest.{0,0,0} M where
  Edge i j := PLift (i = false ∧ j = true)
  up _ x := x

def P : Predicates M where
  n₀ := 0
  n₁ := 0
  phi₀ _ _ := True
  phi₁ _ _ _ a := a = fun _ => false
  compose _ _ _ _ _ _ _ := True

private theorem subtypeEq {α : Type} {p : α → Prop} {x y : Subtype p}
    (e : x.val = y.val) : x = y := by
  cases x
  cases y
  cases e
  rfl

def S : Species M where
  toPredicates := P
  valid _ := by
    constructor
    · intro x y z f g
      exact ⟨⟨fun _ => false, rfl⟩, trivial, fun b _ => subtypeEq b.property⟩
    · intro x y z w f g h p q r s _ _ _ _
      exact subtypeEq (r.property.trans s.property.symm)
    · intro x
      exact ⟨⟨fun _ => false, rfl⟩, fun _ => trivial, fun _ => trivial⟩

-- The object output is the ambient index; every hom type is a singleton.
def q (i : M.Index) : Query (S.cat i) (S.cat i) where
  ψ₀ _ y := y.val = fun _ => i
  objOne _ := ⟨⟨fun _ => i, trivial⟩, rfl, fun _ h => subtypeEq h⟩
  ψ₁ _ _ := True
  arrOne _ := ⟨⟨fun _ => false, rfl⟩, trivial, fun b _ => subtypeEq b.property⟩
  unit _ := trivial
  comp := by intros; trivial

noncomputable def L : Mutation S S := Mutation.interpret q
def d : Description (objects S N) where
  test _ x := x.val = fun _ => false
  one _ := ⟨⟨fun _ => false, trivial⟩, rfl, fun _ h => subtypeEq h⟩

theorem agrees : d.ModelFree := by
  intro i j e k
  have a : (d.pick i).val = fun _ => false := (d.one i).spec
  have b : (d.pick j).val = fun _ => false := (d.one j).spec
  exact (congrFun a k).trans (congrFun b k).symm

theorem output (i : M.Index) :
    ((Mutation.onObj L N) i (d.pick i)).val = fun _ => i :=
  ((q i).objOne (d.pick i)).spec

theorem disagrees : ¬ (d.image (Mutation.onObj L N)).ModelFree := by
  apply (d.failure _).mpr
  refine ⟨false, true, ⟨rfl, rfl⟩, ?_⟩
  intro h
  let k : Fin (0 + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have contra : false = true :=
    ((congrFun (output false) k).symm.trans (h k)).trans (congrFun (output true) k)
  cases contra

theorem unstable : ¬ Stable (Mutation.onObj L N) :=
  fun h => disagrees (d.transfer _ agrees h)
end IV.Example
