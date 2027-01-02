import Align
namespace Multiply
variable {b m : Nat}
abbrev Price (b m : Nat) := Row b m → Row b m → Nat
def matching {α : Type} (e : α → α → Nat) : List α → Nat
| [] => 0
| [_] => 0
| a::d::xs => max (e a d + matching e xs) (matching e (d::xs))

theorem monoCost {α : Type} (e g : α → α → Nat) (le : ∀ a d, e a d ≤ g a d)
    (w : List α) : cost e w ≤ cost g w := by
  induction w with
  | nil => simp [cost]
  | cons a xs ih =>
    cases xs with
    | nil => simp [cost]
    | cons d ys => rw [cost,cost]; exact Nat.add_le_add (le _ _) ih
theorem sparse (M N : Machine b m) (f : MapS b m) (good : fit M N f)
    (e : Price b m) (le : ∀ a d, e a d ≤ charge N f a d)
    (s t : Fin m) (w : List (Fin b)) :
    matching e (trace M s w) ≤ distance (run N t w) (run M s w) := by
  cases w with
  | nil => simp [trace,matching,run,distance]
  | cons x xs =>
    cases xs with
    | nil => simp [trace,matching]
    | cons y ys =>
      have a := sparse M N f good e le (M.step s x) (N.step t x) (y::ys)
      have d := sparse M N f good e le (M.step (M.step s x) y) (N.step (N.step t x) y) ys
      have l := le (s,x) (M.step s x,y)
      simp only [run,trace,distance,good x s t,good y (M.step s x) (N.step t x)] at a ⊢
      rw [matching]
      simp only [charge,delta] at l
      by_cases q : t = f x s
      · subst t; simp only [if_true]; omega
      · simp only [if_neg q]; split at l <;> omega
termination_by w.length

def layer (j : Fin m) (mask : Fin b → Bool) (predict : Row b m → Bool) : Price b m :=
  fun a d => if d.1 = j then delta (predict a) (mask d.2) else 0
def color (f : MapS b m) (j u : Fin m) (x : Fin b) := decide (f x j = u)
def guess (N : Machine b m) (f : MapS b m) (u : Fin m) (a : Row b m) :=
  decide (N.step (f a.2 a.1) a.2 = u)
theorem single (N : Machine b m) (f : MapS b m) (j u : Fin m) (a d : Row b m) :
    layer j (color f j u) (guess N f u) a d ≤ charge N f a d := by
  simp only [layer,charge,delta,guess,color]
  by_cases q : N.step (f a.2 a.1) a.2 = f d.2 d.1
  · by_cases h : d.1 = j
    · subst j; simp [q]
    · simp [h]
  · rw [if_neg q]; split <;> try split
    all_goals omega

def plus (p q : Price b m) : Price b m := fun a d => p a d + q a d
def Outside {α : Type} (p : Fin b) (g : Fin b → α) :=
  ∀ x y, x ≠ p → y ≠ p → g x = g y
def CutTest (p : Fin b) (l : List (Row b m)) (k : Nat) :=
  ∀ (x y : Fin b) (j h : Fin m) (u v : Fin b → Bool) (a d : Row b m → Bool),
    j ≠ h → u x ≠ u y → v x ≠ v y →
    ((x ≠ p ∧ y ≠ p) ∨ (Outside p u ∧ Outside p v)) →
    let e := plus (layer j u a) (layer h v d)
    4*k < cost e l ∨ 2*k < matching e l

theorem uniform (M N : Machine b m) (f : MapS b m) (good : fit M N f)
    (inj : bij f) (s t : Fin m) (w : List (Fin b)) (p : Fin b) (k : Nat)
    (test : CutTest p (trace M s w) k)
    (near : distance (run N t w) (run M s w) ≤ 2*k) : ∀ x, f x = f p := by
  have pair (x y : Fin b) (cond : (x ≠ p ∧ y ≠ p) ∨ Outside p f) : f x = f y := by
    funext j
    apply Classical.byContradiction
    intro ne
    obtain ⟨h,he⟩ := full _ (inj y) (f x j)
    have diff : j ≠ h := by intro eq; subst h; exact ne he.symm
    have hh : f x h ≠ f x j := fun u => diff (inj x _ _ u.symm)
    let u := f x j
    have r := test x y j h (color f j u) (color f h u) (guess N f u) (guess N f u)
      diff (by simp [color,u,Ne.symm ne]) (by simp [color,u,hh,he])
      (by
        rcases cond with a|a
        · exact Or.inl a
        · right; constructor <;> intro i l hi hl <;> simp [color,a i l hi hl])
    let e := plus (layer j (color f j u) (guess N f u)) (layer h (color f h u) (guess N f u))
    have bound (a d : Row b m) : e a d ≤ charge N f a d := by
      unfold e plus
      by_cases q : d.1 = j
      · have l : d.1 ≠ h := by rw [q]; exact diff
        rw [show layer h (color f h u) (guess N f u) a d = 0 by simp [layer,l],Nat.add_zero]
        exact single _ _ _ _ _ _
      · rw [show layer j (color f j u) (guess N f u) a d = 0 by simp [layer,q],Nat.zero_add]
        exact single _ _ _ _ _ _
    change 4*k < cost e _ ∨ 2*k < matching e _ at r
    have o := monoCost _ _ bound (trace M s w)
    have h1 := doubleBound M N f good s t w
    have h2 := sparse M N f good e bound s t w
    omega
  exact fun x => pair x p (Or.inr (fun i j hi hj => pair i j (.inl ⟨hi,hj⟩)))
#print axioms uniform
