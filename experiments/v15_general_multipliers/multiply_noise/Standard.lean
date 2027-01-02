import Ring
import Mask
namespace Multiply
variable {b m : Nat}
def triple (k : Nat) (x y z : Fin b) :=
  List.replicate k x ++ (List.replicate k y ++ [z])
def ring (k : Nat) (x y : Fin b) :
    List (Row b m × Fin b) → List (Group b m)
| [] => []
| (a,z)::s => (a,triple k x y z)::ring k y z s
def pick (u : Fin b → Bool) (l : List (Fin b)) :=
  decide (penalty u true l ≤ penalty u false l)
def readColors (k : Nat) (u : Fin b → Bool) (x y : Fin b) :
    List (Row b m × Fin b) → List (Bool × Bool)
| [] => []
| (_,z)::s => (u z,pick u (triple k x y z)) :: readColors k u y z s
theorem penaltyCopies (k : Nat) (u : Fin b → Bool) (q : Bool) (x : Fin b) (l : List (Fin b)) :
    penalty u q (List.replicate k x ++ l) = k*miss (u x) q + penalty u q l := by
  have e : delta q (u x) = miss (u x) q := by cases q <;> cases u x <;> rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,penalty,ih,e,Nat.succ_mul];omega
theorem triplePenalty (k : Nat) (u : Fin b → Bool) (x y z : Fin b) (q : Bool) :
    penalty u q (triple k x y z) = fee k (u x) (u y) (u z) q := by
  unfold triple fee
  rw [penaltyCopies,penaltyCopies,penalty,penalty]
  have e : delta q (u z) = miss (u z) q := by cases q <;> cases u z <;> rfl
  rw [e];omega
theorem minPenalty (u : Fin b → Bool) (l : List (Fin b)) :
    min (penalty u false l) (penalty u true l) = penalty u (pick u l) l := by
  unfold pick
  by_cases e : penalty u true l ≤ penalty u false l
  · simp [e,Nat.min_eq_right e]
  · simp [e,Nat.min_eq_left (Nat.le_of_not_le e)]
theorem readCost (k : Nat) (u : Fin b → Bool) (x y : Fin b)
    (s : List (Row b m × Fin b)) :
    score u (ring k x y s) = walk k (u x) (u y) (readColors k u x y s) := by
  induction s generalizing x y with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a,z⟩ := a
    rw [ring,score,minPenalty,triplePenalty,readColors,walk,ih]
def finalPair (x y : Fin b) : List (Row b m × Fin b) → Fin b × Fin b
| [] => (x,y)
| (_,z)::l => finalPair y z l
theorem readEnd (k : Nat) (u : Fin b → Bool) (x y : Fin b)
    (s : List (Row b m × Fin b)) :
    finish (u x) (u y) (readColors k u x y s) =
    (u (finalPair x y s).1,u (finalPair x y s).2) := by
  induction s generalizing x y with
  | nil => rfl
  | cons a l ih => cases a; rw [readColors,finish,finalPair,ih]
theorem readDigits (k : Nat) (u : Fin b → Bool) (x y : Fin b)
    (s : List (Row b m × Fin b)) :
    (readColors k u x y s).map Prod.fst = (s.map Prod.snd).map u := by
  induction s generalizing x y with
  | nil => rfl
  | cons a l ih => cases a;simp [readColors,ih]
theorem ringScore (k : Nat) (hk : 1 ≤ k) (u : Fin b → Bool) (x y : Fin b)
    (s : List (Row b m × Fin b)) (len : 3 ≤ s.length) (cl : finalPair x y s=(x,y))
    (ch : ∃ z ∈ s.map Prod.snd, u z ≠ u x) :
    2*k+1 ≤ score u (ring k x y s) := by
  rw [readCost]
  apply circleFee _ hk
  · have h := congrArg List.length (readDigits k u x y s)
    simp only [List.length_map] at h
    omega
  · rw [readEnd,cl]
  · obtain ⟨z,h,q⟩ := ch
    have mem : u z ∈ (readColors k u x y s).map Prod.fst := by
      rw [readDigits]; exact List.mem_map.mpr ⟨_,h,rfl⟩
    obtain ⟨a,ha,v⟩ := List.mem_map.mp mem
    exact Or.inr ⟨a,ha,by rw [v]; exact q⟩
#print axioms ringScore
