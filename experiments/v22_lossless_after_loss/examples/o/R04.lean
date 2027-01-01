import R03
namespace IV.Cat
variable {C : Cat} {x y z : C.Obj}

def Inverse (f : C.Hom x y) (g : C.Hom y x) :=
  seq f g = C.id x ∧ seq g f = C.id y

def Iso (f : C.Hom x y) := ∃ g, Inverse f g
def Isomorphic (x y : C.Obj) := ∃ f : C.Hom x y, Iso f
def Auto (f : C.Hom x x) := Iso f

theorem Inverse.flip {f : C.Hom x y} {g : C.Hom y x} (a : Inverse f g) :
    Inverse g f := ⟨a.2, a.1⟩

theorem oppositeSides {f : C.Hom x y} {g k : C.Hom y x}
    (a : seq f g = C.id x) (b : seq k f = C.id y) : g = k := by
  calc
    g = seq (seq k f) g := by rw [b, left]
    _ = seq k (seq f g) := assoc _ _ _
    _ = k := by rw [a, right]

theorem Iso.single {f : C.Hom x y} (a : Iso f) : Single (Inverse f) := by
  obtain ⟨g, hg⟩ := a
  exact ⟨g, hg, fun _ hk => oppositeSides hk.1 hg.2⟩

theorem Inverse.chain {f : C.Hom x y} {g : C.Hom y x}
    {h : C.Hom y z} {k : C.Hom z y} (a : Inverse f g) (b : Inverse h k) :
    Inverse (seq f h) (seq k g) := by
  constructor
  · rw [assoc, ← assoc h, b.1, left, a.1]
  · rw [assoc, ← assoc g, a.2, left, b.2]

theorem Iso.chain {f : C.Hom x y} {h : C.Hom y z}
    (a : Iso f) (b : Iso h) : Iso (seq f h) := by
  obtain ⟨_, ha⟩ := a
  obtain ⟨_, hb⟩ := b
  exact ⟨_, ha.chain hb⟩

theorem isoEquiv (C : Cat) : Equivalence (@Isomorphic C) := by
  constructor
  · intro x
    exact ⟨C.id x, C.id x, left _, left _⟩
  · rintro x y ⟨_, _, h⟩
    exact ⟨_, _, h.flip⟩
  · rintro x y z ⟨_, a⟩ ⟨_, b⟩
    exact ⟨_, a.chain b⟩

end IV.Cat
