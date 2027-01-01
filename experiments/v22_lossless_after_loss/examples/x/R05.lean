import R04
namespace Spec
universe u v
variable {O : Type u} {H : O → O → Type v}
namespace Cat
variable (K : Cat H) {x y z : O}
def Inverse (f : H x y) (g : H y x) : Prop :=
  K.mul f g = K.one x ∧ K.mul g f = K.one y
def Iso (f : H x y) : Prop := ∃ g, K.Inverse f g
def Isomorphic (x y : O) : Prop := ∃ f : H x y, K.Iso f
abbrev Aut (x : O) := {f : H x x // K.Iso f}

theorem split_unique {f : H x y} {g h : H y x}
    (l : K.mul f g = K.one x) (r : K.mul h f = K.one y) : h = g := by
  calc
    h = K.mul h (K.one x) := (K.right h).symm
    _ = K.mul h (K.mul f g) := by rw [l]
    _ = K.mul (K.mul h f) g := (K.assoc _ _ _).symm
    _ = g := by rw [r, K.left]

theorem inverse_unique {f : H x y} (hf : K.Iso f) : Unique (K.Inverse f) := by
  obtain ⟨g, hg⟩ := hf
  exact ⟨g, hg, fun _ hh => K.split_unique hg.1 hh.2⟩

theorem join {f : H x y} {g : H y z} {r : H y x} {s : H z y}
    (a : K.mul f r = K.one x) (b : K.mul g s = K.one y) :
    K.mul (K.mul f g) (K.mul s r) = K.one x := by
  rw [K.assoc, ← K.assoc g, b, K.left, a]

theorem iso_mul {f : H x y} {g : H y z} (hf : K.Iso f) (hg : K.Iso g) :
    K.Iso (K.mul f g) := by
  obtain ⟨r, hr⟩ := hf
  obtain ⟨s, hs⟩ := hg
  exact ⟨_, K.join hr.1 hs.1, K.join hs.2 hr.2⟩

theorem equivalence : Equivalence K.Isomorphic where
  refl a := ⟨K.one a, K.one a, K.left _, K.left _⟩
  symm := by
    rintro a b ⟨f, g, h, k⟩
    exact ⟨g, f, k, h⟩
  trans := by
    rintro a b c ⟨_, hf⟩ ⟨_, hg⟩
    exact ⟨_, K.iso_mul hf hg⟩
end Cat

theorem Product.iso_rel (P : Product H) (ex : ∀ x, ∃ e, P.UnitAt x e)
    {x y : O} (f : H x y) :
    (P.cat ex).Iso f ↔ ∃ g : H y x,
      P.C f g ((P.cat ex).one x) ∧ P.C g f ((P.cat ex).one y) := by
  have step : ∀ {a b c} (p : H a b) (q : H b c) (r : H a c),
      P.C p q r ↔ (P.cat ex).graph.C p q r := by
    intro a b c p q r
    rw [P.round ex]
  unfold Cat.Iso Cat.Inverse
  apply exists_congr
  intro g
  rw [step f, step g]
  exact and_congr eq_comm eq_comm
end Spec
