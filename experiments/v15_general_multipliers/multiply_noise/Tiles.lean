import Reduction
namespace Multiply
variable {b m : Nat}
-- A local certificate splits the true trace into segments. Each segment
-- forces at least the indicated number of errors for any incoming state.
inductive Tiles (M : Machine b m) (a : Row b m) : List (Row b m) → Nat → Prop
| empty : Tiles M a [] 0
| skip (x l n) : Tiles M a l n → Tiles M a (x::l) n
| hit (x l n) : Tiles M a l n → Tiles M a (a::x::l) (n+1)
| extra (x y z l n) (ne : x ≠ a) (ny : y.2 ≠ a.2)
    (prop : ∀ i, i ≠ y.1 → M.step i y.2 ≠ M.step y.1 y.2) :
    Tiles M a l n → Tiles M a (x::a::y::z::l) (n+2)

def bad (M : Machine b m) (a : Row b m) (q t : Fin m) : List (Row b m) → Nat
| [] => 0
| x::xs => delta t x.1 + bad M a q ((patch M a q).step t x.2) xs

theorem measure (M : Machine b m) (a : Row b m) (q t s : Fin m)
    (sep : ∀ x i j, M.out i x = M.out j x → i = j) (w : List (Fin b)) :
    bad M a q t (trace M s w) = distance (run (patch M a q) t w) (run M s w) := by
  induction w generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    rw [trace,bad,ih,run.eq_2 _ t x,run.eq_2 M s x,distance,Nat.add_comm]
    have iff : (patch M a q).out t x = M.out s x ↔ t = s :=
      ⟨sep x t s,fun h => by subst t;rfl⟩
    simp only [delta,iff]

def Path (M : Machine b m) : List (Row b m) → Prop
| [] => True
| [_] => True
| x::y::l => M.step x.1 x.2 = y.1 ∧ Path M (y::l)
theorem tracePath (M : Machine b m) (s : Fin m) (w : List (Fin b)) :
    Path M (trace M s w) := by
  induction w generalizing s with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨rfl,ih _⟩
theorem dropPath {M : Machine b m} {x : Row b m} {l : List (Row b m)}
    (h : Path M (x::l)) : Path M l := by
  cases l with
  | nil => trivial
  | cons y ys => exact h.2

theorem charged (M : Machine b m) (a : Row b m) (q : Fin m) (n : Nat)
    (l : List (Row b m)) (neq : q ≠ rowOut M a)
    (cert : Tiles M a l n) (h : Path M l) (t : Fin m) : n ≤ bad M a q t l := by
  induction cert generalizing t with
  | empty => exact Nat.zero_le _
  | skip x l n _ ih =>
    rw [bad]
    exact Nat.le_trans (ih (dropPath h) _) (Nat.le_add_left _ _)
  | hit x l n _ ih =>
    have g := dropPath (dropPath h)
    rw [bad,bad]
    have e : 1 ≤ delta t a.1 + delta ((patch M a q).step t a.2) x.1 := by
      by_cases nt : t = a.1
      · subst t
        have ne : q ≠ x.1 := by rw [← h.1];exact neq
        simp [delta,patch,ne]
      · simp [delta,nt]
    exact by
      have u := ih g ((patch M a q).step ((patch M a q).step t a.2) x.2)
      omega
  | extra x y z l n ne ny prop _ ih =>
    have g := dropPath (dropPath (dropPath (dropPath h)))
    let B := patch M a q
    let r := B.step t x.2
    let s := B.step r a.2
    let v := B.step s y.2
    have e : 2 ≤ delta t x.1 + delta r a.1 + delta s y.1 + delta v z.1 := by
      have e1 : t = x.1 → r = a.1 := by
        intro ht; simp [r,B,patch,ht,ne,h.1]
      have e2 : r = a.1 → s ≠ y.1 := by
        intro hr
        have nq : q ≠ y.1 := by rw [← h.2.1]; exact neq
        simp [s,B,patch,hr,nq]
      have e3 : s ≠ y.1 → v ≠ z.1 := by
        intro hs
        have hq : (s,y.2) ≠ a := by
          intro z; have eq := congrArg Prod.snd z; exact ny eq
        simp [v,B,patch,hq,← h.2.2.1,prop s hs]
      unfold delta
      split <;> split <;> split <;> split <;> first | omega | simp_all
    rw [bad,bad,bad,bad]
    have u := ih g (B.step v z.2)
    change _ ≤ delta t x.1 + (delta r a.1 + (delta s y.1 + (delta v z.1 + bad M a q (B.step v z.2) l)))
    omega

def exits (a : Row b m) := cost (fun r (_ : Row b m) => if r=a then 1 else 0)
theorem stable (M : Machine b m) (a : Row b m) (q : Fin m)
    (neq : q ≠ rowOut M a) (keep : ∀ i, i ≠ a.1 → M.step i a.2 ≠ M.step a.1 a.2)
    (l : List (Row b m)) (h : Path M l) (t : Fin m) :
    exits a l + (match l with | [] => 0 | x::_ => delta t x.1) ≤ bad M a q t l := by
  induction l generalizing t with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have g := ih (dropPath h) ((patch M a q).step t x.2)
    rw [bad]
    cases l with
    | nil => simp [exits,cost,bad]
    | cons y ys =>
      unfold exits at *
      rw [cost]
      simp only at g ⊢
      by_cases hx : x=a
      · subst x
        have e : (patch M a q).step t a.2 ≠ y.1 := by
          rw [← h.1]
          by_cases ht : t = a.1
          · subst t;simpa [patch] using (show q ≠ M.step a.1 a.2 from neq)
          · have v : (t,a.2) ≠ a := fun eq => ht (congrArg Prod.fst eq)
            simp [patch,v,keep t ht]
        rw [if_pos rfl]
        rw [show delta ((patch M a q).step t a.2) y.1 = 1 from if_neg e] at g
        omega
      · rw [if_neg hx]; omega
#print axioms charged
#print axioms stable
