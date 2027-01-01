namespace IV

universe u v

-- A single interpretation of the three predicates in Definition 3.1.
structure Data where
  Obj : Type u
  Hom : Obj → Obj → Type v
  Comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z → Prop

def Single {α : Sort u} (R : α → Prop) := ∃ a, R a ∧ ∀ b, R b → b = a

theorem Single.unique {α : Sort u} {R : α → Prop} (h : Single R)
    {a b : α} (ha : R a) (hb : R b) : a = b := by
  obtain ⟨_, _, h⟩ := h
  exact (h _ ha).trans (h _ hb).symm

namespace Data
variable (D : Data)

def UnitAt {x : D.Obj} (e : D.Hom x x) : Prop :=
  (∀ {y} (f : D.Hom x y), D.Comp e f f) ∧
  (∀ {y} (g : D.Hom y x), D.Comp g e g)

structure Laws : Prop where
  total : ∀ {x y z} (f : D.Hom x y) (g : D.Hom y z), Single (D.Comp f g)
  assoc : ∀ {x y z w} {f : D.Hom x y} {g : D.Hom y z} {h : D.Hom z w}
     {p : D.Hom x z} {q : D.Hom y w} {r s : D.Hom x w},
     D.Comp f g p → D.Comp g h q → D.Comp p h r → D.Comp f q s → r = s
  unit : ∀ x, ∃ e : D.Hom x x, D.UnitAt e

variable {D}
theorem Laws.singleUnit (l : D.Laws) (x : D.Obj) :
    Single (fun e : D.Hom x x => D.UnitAt e) := by
  obtain ⟨e, he⟩ := l.unit x
  refine ⟨e, he, ?_⟩
  intro d hd
  exact (l.total e d).unique (he.1 d) (hd.2 e)

end Data
end IV
