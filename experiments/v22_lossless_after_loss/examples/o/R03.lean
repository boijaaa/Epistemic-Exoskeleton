import R02
namespace IV
universe u v

-- An interface for interpreting formulas. No closure assumptions on the models.
structure Models where
  Index : Type u
  SetOf : Index → Type v
  represented : (i : Index) → (n : Nat) → ((Fin (n+1) → SetOf i) → Prop) → Prop

abbrev Tuple (M : Models) (i : M.Index) (n : Nat) := Fin (n+1) → M.SetOf i

structure Predicates (M : Models) where
  n₀ : Nat
  n₁ : Nat
  phi₀ : (i : M.Index) → Tuple M i n₀ → Prop
  phi₁ : (i : M.Index) → Tuple M i n₀ → Tuple M i n₀ → Tuple M i n₁ → Prop
  compose : (i : M.Index) → Tuple M i n₀ → Tuple M i n₀ → Tuple M i n₀ →
    Tuple M i n₁ → Tuple M i n₁ → Tuple M i n₁ → Prop

variable {M : Models}

def Predicates.atModel (P : Predicates M) (i : M.Index) : Data where
  Obj := {x // P.phi₀ i x}
  Hom x y := {f // P.phi₁ i x.val y.val f}
  Comp := fun {x y z} f g h => P.compose i x.val y.val z.val f.val g.val h.val

structure Species (M : Models) extends Predicates M where
  valid : ∀ i, (toPredicates.atModel i).Laws

namespace Species
variable (S : Species M)

def cat (i : M.Index) : Cat := ⟨S.toPredicates.atModel i, S.valid i⟩
def Small₀ : Prop := ∀ i, M.represented i S.n₀ (S.phi₀ i)
def Small₁ : Prop := ∀ i, ∀ x y : (S.cat i).Obj,
  M.represented i S.n₁ (S.phi₁ i x.val y.val)

-- Existence and uniqueness of the raw tuple subject to both tests.
theorem uniqueTuple {i : M.Index} {x y z : (S.cat i).Obj}
    (f : (S.cat i).Hom x y) (g : (S.cat i).Hom y z) :
    Single (fun h => S.phi₁ i x.val z.val h ∧
      S.compose i x.val y.val z.val f.val g.val h) := by
  let p := Cat.seq f g
  refine ⟨p.val, ⟨p.property, (Cat.graph f g p).mpr rfl⟩, ?_⟩
  intro h hh
  let a : (S.cat i).Hom x z := ⟨h, hh.1⟩
  have eq : a = p := (Cat.graph f g a).mp hh.2
  exact congrArg Subtype.val eq

end Species
end IV
