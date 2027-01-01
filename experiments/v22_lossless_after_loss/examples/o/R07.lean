import R06
namespace IV
universe u v
variable {M : Models}

-- A nesting witness can record which ambient model contains both universes.
structure Nest (M : Models) where
  Edge : M.Index → M.Index → Type u
  up : {i j : M.Index} → Edge i j → M.SetOf i → M.SetOf j

def Nest.matches (N : Nest M) {i j : M.Index} (e : N.Edge i j) {n : Nat}
    (x : Tuple M i n) (y : Tuple M j n) : Prop := ∀ k, N.up e (x k) = y k

structure SectionType (N : Nest M) where
  fiber : M.Index → Type v
  same : {i j : M.Index} → N.Edge i j → fiber i → fiber j → Prop

variable (S : Species M) (N : Nest M)

def objects : SectionType N where
  fiber i := (S.cat i).Obj
  same e x y := N.matches e x.val y.val

structure Arrow (C : Cat) where
  src : C.Obj
  tgt : C.Obj
  hom : C.Hom src tgt

def arrows : SectionType N where
  fiber i := Arrow (S.cat i)
  same e f g := N.matches e f.src.val g.src.val ∧ N.matches e f.tgt.val g.tgt.val ∧
    N.matches e f.hom.val g.hom.val

variable {N}
structure Description (A : SectionType N) where
  test : ∀ i, A.fiber i → Prop
  one : ∀ i, Single (test i)

namespace Description
variable {A : SectionType N} (d : Description A)

noncomputable def pick (i : M.Index) : A.fiber i := (d.one i).val

def ModelFree : Prop :=
  ∀ {i j} (e : N.Edge i j), A.same e (d.pick i) (d.pick j)

-- Only upward existence for witnesses is needed.
theorem criterion : d.ModelFree ↔
    ∀ {i j} (e : N.Edge i j) (x : A.fiber i), d.test i x →
      ∃ y : A.fiber j, A.same e x y ∧ d.test j y := by
  constructor
  · intro h i j e x hx
    rw [(d.one i).unique hx (d.one i).spec]
    exact ⟨d.pick j, h e, (d.one j).spec⟩
  · intro h i j e
    obtain ⟨y, hy, ht⟩ := h e (d.pick i) (d.one i).spec
    have eq : y = d.pick j := (d.one j).unique ht (d.one j).spec
    exact eq ▸ hy

end Description
end IV
