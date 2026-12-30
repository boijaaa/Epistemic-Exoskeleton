import EvenPairs
import EvenBoundary
import WideEven
namespace Rigid.EvenStrip
open Kind Wide

theorem which {b lo d tail p : Nat} {e : List (List Nat)}
    (h : row b lo d tail e p ≠ []) :
    (∃ i, Regular b lo d tail i ∧ row b lo d tail e p = Pair i d) ∨
     row b lo d tail e p ∈ e := by
  by_cases ha : Regular b lo d tail p
  · left; refine ⟨p,ha,?_⟩
    unfold row; exact if_pos ha
  by_cases hc : d ≤ p ∧ Regular b lo d tail (p-d)
  · have z : d ≠ 0 := by intro eq; subst d; exact ha hc.2
    left; refine ⟨p-d,hc.2,?_⟩
    unfold Regular at ha hc
    simp only [row,ha,hc,and_self,if_false,if_true,Pair,z,Nat.sub_add_cancel hc.1]
    rw [if_pos (by simp; omega)]
  right
  unfold Regular at ha hc
  simp only [row,ha,hc,if_false] at h ⊢
  cases he : e.find? (fun g => g.contains p) with
  | none => rw [he] at h; exact False.elim (h rfl)
  | some g => exact List.mem_of_find?_eq_some he

theorem absent {b lo d tail p : Nat} {e : List (List Nat)}
    (miss : ¬Regular b lo d tail p)
    (miss' : ¬(d ≤ p ∧ Regular b lo d tail (p-d)))
    (edge : ∀ g ∈ e, p ∉ g) : row b lo d tail e p = [] := by
  have eq : e.find? (fun g => g.contains p) = none :=
    List.find?_eq_none.mpr (by intro g h; simpa using edge g h)
  unfold Regular at miss miss'
  simp only [row,miss,miss',if_false,eq];rfl

theorem no_one {b t d : Nat} (hb : 16 ≤ b) (par : b%2=0) (tlo : t < b)
    (f : family t = down d) : ev b t 1 = [] := by
  have h := down_eq f
  have hd := show 5 ≤ d ∧ d < b by have := family_ok tlo; rw [f] at this; exact this
  simp only [ev,show ¬ t<10 by omega,show t%2≠0 by omega,if_false]
  apply absent (by unfold Regular;omega) (by unfold Regular;omega)
  simp [D,B]; refine ⟨by omega,?_⟩; intro a _ha;omega

theorem no_two {b t d : Nat} (hb : 16 ≤ b) (par : b%2=0) (tlo : t < b)
    (f : family t = up d) : ev b t 2 = [] := by
  have h := up_eq f
  have hd := show 5 ≤ d ∧ d < b by have := family_ok tlo; rw [f] at this; exact this
  simp only [ev,show ¬ t<10 by omega,show t%2=0 by omega,if_false,if_true]
  apply absent (by unfold Regular;omega) (by unfold Regular;omega)
  simp [C,A]; refine ⟨by omega,by omega,by omega,?_⟩; intro a _ha;omega

theorem no_B {b t d i : Nat} (hb : 16 ≤ b) (par : b%2=0) (tlo : t < b)
    (f : family t = down d) (hi : i=2 ∨ i=3) : ev b t (B b i) = [] := by
  have h := down_eq f
  have hd := show 5 ≤ d ∧ d < b by have := family_ok tlo; rw [f] at this; exact this
  simp only [ev,show ¬ t<10 by omega,show t%2≠0 by omega,if_false]
  apply absent (by unfold Regular B;omega) (by unfold Regular B;omega)
  simp [D,B]; refine ⟨by omega,?_⟩; intro a ha;omega

theorem no_V {b t : Nat} (hb : 16 ≤ b) (par : b%2=0) (tlo : t < b)
    (h : ev b t 2 ≠ []) : family t ≠ pos ∧ ∀ d, family t ≠ up d := by
  refine ⟨?_, fun d eq => h (no_two hb par tlo eq)⟩
  intro f
  have ht := initial (r:=t) (Or.inl f)
  simp only [family,ht,if_true] at f
  have e : t=0 ∨ t=1 ∨ t=8 := by
    split at f
    · assumption
    split at f <;> first | contradiction | (split at f <;> contradiction)
  apply h
  rcases e with rfl|rfl|rfl <;> rw [ev_initial (by decide)] <;> simp only [even] <;>
    apply absent (by unfold Regular;omega) (by unfold Regular;omega) <;> simp <;> omega

theorem no_U {b t : Nat} (hb : 16 ≤ b) (par : b%2=0) (tlo : t < b)
    (h : ev b t 1 ≠ []) (h1 : ev b t (b-1) ≠ []) (h2 : ev b t (b-2) ≠ []) :
    family t ≠ core ∧ family t ≠ seven ∧ ∀ d, family t ≠ down d := by
  refine ⟨?_, ?_, fun d eq => h (no_one hb par tlo eq)⟩
  · intro f
    have ht := initial (r:=t) (Or.inr (Or.inr (Or.inl f)))
    simp only [family,ht,if_true] at f
    have e : t=3 ∨ t=4 ∨ t=5 ∨ t=9 := by
      split at f
      · contradiction
      split at f
      · contradiction
      split at f <;> first | contradiction | omega
    rcases e with rfl|rfl|rfl|rfl
    · apply h1
      rw [ev_initial (by decide)]
      simp only [even]
      apply absent (by unfold Regular;omega) (by unfold Regular;omega)
      simp
    all_goals apply h; rw [ev_initial (by decide)]; simp only [even]
    all_goals apply absent (by unfold Regular;omega) (by unfold Regular;omega) <;> simp <;> omega
  · intro f
    have ht := initial (r:=t) (Or.inr (Or.inr (Or.inr f)))
    simp only [family,ht,if_true] at f
    have e : t=7 := by
      split at f
      · contradiction
      split at f
      · contradiction
      split at f <;> first | contradiction | omega
    subst t
    apply h2
    rw [ev_initial (by decide)]
    simp only [even]
    apply absent (by unfold Regular;omega) (by unfold Regular;omega)
    simp;omega

end Rigid.EvenStrip
