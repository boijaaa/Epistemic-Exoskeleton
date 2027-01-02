import Compact
namespace Compact
open Multiplication ShortestBFS

variable {b m : Nat} (A : Machine (Fin m) (Fin b) (Fin b)) (o : Fin m) (zero : Fin b)

abbrev Node (m b : Nat) :=
  Option (Fin b × (Scene (Fin m) (Fin b) × Rep (Fin m) (Fin b)))

def advanceSlot : Node m b → Fin b → Node m b
  | none,p => some (p, (o,p), id)
  | some (anchor,x),q => some (anchor, step A x q)

def Success : Node m b → Prop
  | none => False
  | some (p,x) => Accept A p x.2

theorem project (p : Fin b) (x : Scene (Fin m) (Fin b) × Rep (Fin m) (Fin b)) (w : List (Fin b)) :
    walk (advanceSlot A o) (some (p,x)) w = some (p,walk (step A) x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons q _ ih => exact ih (step A x q)

variable (hg : Good A o) (hm : 2 ≤ m)
include zero hg hm in
theorem correct (w : List (Fin b)) :
    Success A (walk (advanceSlot A o) none w) ↔ EnoughByAnswer A o w := by
  cases w with
  | nil =>
    constructor
    · exact False.elim
    · intro h
      obtain ⟨q,hq⟩ := all_seen hg h (exists_ne _ (digits_nodup m)
        (by rw [digits_length];exact hm)) (o,zero)
      simp [Multiplication.trans] at hq
  | cons p w =>
    rw [walk,advanceSlot,project]
    exact (enough_iff A o hg (digits m) (digits_nodup m) (mem_digits m)
      (by rw [digits_length];exact hm) p w).symm

noncomputable def flag (x : Node m b) : Bool :=
  @decide (Success A x) (Classical.propDecidable _)

noncomputable def op (B : Nat) (v : Node m b → Nat) (x : Node m b) :=
  if flag A x then B * v x else
    Multiplication.total ((digits b).map fun p => v (advanceSlot A o x p))

noncomputable def packed (B n : Nat) (x : Node m b) :=
  Transfer.power (op A o B) n (fun y => if flag A y then 1 else 0) x

include zero hg hm in
theorem same_score (B n : Nat) (w : List (Fin b)) :
    packed A o B n (walk (advanceSlot A o) none w) =
    Transfer.score A B n (walk (advance A) (initial A o zero) w) := by
  induction n generalizing w with
  | zero =>
    rw [Transfer.score_zero]
    have he : flag A (walk (advanceSlot A o) none w) = true ↔
        accepted (walk (advance A) (initial A o zero) w) = true := by
      rw [accepted_iff,←correct A o zero hg hm w]; simp [flag]
    change (if flag A (walk (advanceSlot A o) none w) then 1 else 0) = _
    simp only [he]
  | succ n ih =>
    unfold packed
    rw [Transfer.power,op,Transfer.score_succ]
    have he : flag A (walk (advanceSlot A o) none w) = true ↔
        accepted (walk (advance A) (initial A o zero) w) = true := by
      rw [accepted_iff,←correct A o zero hg hm w]; simp [flag]
    simp only [he]
    split
    · rename_i ha
      have h := congrArg (fun a => B*a) (ih w)
      dsimp only at h
      rw [Transfer.score_goal A B n _ ha,Nat.mul_comm B (B^n),←Nat.pow_succ] at h
      exact h
    · congr 1;apply List.map_congr_left
      intro p _
      have := ih (w++[p])
      rw [walk_append,walk_append] at this
      exact this

noncomputable def read (U : Nat) :=
  U - Nat.log2 (packed A o (Transfer.radix b U) U none) / Transfer.width b U

include zero hg hm in
theorem exact {L U : Nat} (h : Shortest (EnoughByAnswer A o) L) (hu : L ≤ U) :
    read A o U = L := by
  have e : packed A o (Transfer.radix b U) U none =
      Transfer.score A (Transfer.radix b U) U (initial A o zero) :=
    same_score A o zero hg hm _ _ []
  unfold read
  rw [e]
  exact Transfer.readLength_eq A o zero h hu

#print axioms exact
end Compact
