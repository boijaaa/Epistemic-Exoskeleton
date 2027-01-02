import Packing
namespace Multiply
variable {b m : Nat}
def pay (p : Price b m) : List (Edge (Row b m)) → Nat
| [] => 0
| a::l => p a.1 a.2 + pay p l
theorem payPerm (p : Price b m) (E D : List (Edge (Row b m))) (h : E.Perm D) :
    pay p E = pay p D := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [pay] at ih ⊢;omega
  | swap => simp only [pay];omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem payPath (p : Price b m) (l : List (Row b m)) : pay p (links l) = cost p l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => rw [links,cost,← ih];rfl

theorem costPlus (p q : Price b m) (l : List (Row b m)) :
    cost (plus p q) l = cost p l + cost q l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => rw [cost,cost.eq_3 p,cost.eq_3 q,ih]; unfold plus;omega

def thin (e : Price b m) (l : List (Row b m)) :=
  ∀ x y z, (x,y) ∈ links l → (y,z) ∈ links l → e x y = 0 ∨ e y z = 0
theorem matchThin (e p : Price b m) (l : List (Row b m)) (h : thin e l)
    (le : ∀ x y, (x,y) ∈ links l → e x y ≤ p x y) :
    cost e l ≤ matching p l := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons x l =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons y l =>
      have sub (a b) (u : (a,b) ∈ links (y::l)) : (a,b) ∈ links (x::y::l) :=
        by rw [links];exact List.mem_cons.mpr (.inr u)
      have mem : (x,y) ∈ links (x::y::l) := by rw [links];simp
      have hi := le _ _ mem
      rw [cost,matching]
      by_cases g : e x y = 0
      · rw [g,Nat.zero_add]
        exact Nat.le_trans (matchThin e p (y::l) (fun a b c i j => h a b c (sub _ _ i) (sub _ _ j))
          (fun a b i => le a b (sub _ _ i))) (Nat.le_max_right _ _)
      apply Nat.le_trans _ (Nat.le_max_left _ _)
      apply Nat.add_le_add hi
      cases l with
      | nil => simp [cost,matching]
      | cons z l =>
        have hz := (h x y z mem (sub y z (by rw [links];simp))).resolve_left g
        rw [cost,hz,Nat.zero_add]
        have ss (a b) (i : (a,b) ∈ links (z::l)) := sub a b (by rw [links];exact List.mem_cons.mpr (.inr i))
        exact matchThin e p (z::l) (fun a b c i j => h a b c (ss _ _ i) (ss _ _ j))
          (fun a b i => le a b (ss _ _ i))
termination_by l.length
