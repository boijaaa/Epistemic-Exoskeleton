import Weighted
namespace Multiply
-- A sequence of rows starts at two colors x,y, and each row appends a
-- color (the first coordinate) and chooses a prediction (the second).
theorem fromFlat (k : Nat) (hk : 1 ≤ k) (x : Bool) (w : List (Bool × Bool))
    (change : ∃ a ∈ w, a.1 ≠ x) :
    1 + k * miss x (finish x x w).1 ≤ walk k x x w := by
  induction w with
  | nil => simp at change
  | cons a w ih =>
    obtain ⟨z,q⟩ := a
    rw [finish,walk]
    by_cases e : z=x
    · subst z
      have f : ∃ a ∈ w, a.1 ≠ x := by simpa using change
      have := ih f;omega
    · have a := extra k hk x x z q (Ne.symm e)
      have b := segment k x z w
      omega
theorem flatEnd (x : Bool) (w : List (Bool × Bool))
    (diff : (finish x x w).1 ≠ (finish x x w).2) : ∃ a ∈ w, a.1 ≠ x := by
  induction w with
  | nil => exact False.elim (diff rfl)
  | cons a w ih =>
    obtain ⟨z,q⟩ := a
    by_cases e : z=x
    · subst z
      obtain ⟨a,h,s⟩ := ih diff
      exact ⟨a,List.mem_cons.mpr (.inr h),s⟩
    · exact ⟨(z,q),by simp,e⟩

theorem circleFee (k : Nat) (hk : 1 ≤ k) (x y : Bool) (w : List (Bool × Bool))
    (len : 3 ≤ w.length) (cl : finish x y w = (x,y))
    (varied : x ≠ y ∨ ∃ a ∈ w, a.1 ≠ x) :
    2*k+1 ≤ walk k x y w := by
  by_cases e : x=y
  · subst y
    have ch := varied.resolve_left (fun h => h rfl)
    clear varied len
    induction w with
    | nil => simp at ch
    | cons a w ih =>
      obtain ⟨z,q⟩ := a
      by_cases t : z=x
      · subst z
        have := ih cl (by simpa using ch)
        rw [walk];omega
      · cases w with
        | nil => exact False.elim (t (congrArg Prod.snd cl))
        | cons a w =>
          obtain ⟨v,d⟩ := a
          exact cyclic k hk x z v q d w (Ne.symm t) (congrArg Prod.fst cl)
  match w with
  | (z,q)::(v,d)::(r,s)::l =>
    let tail := (v,d)::(r,s)::l
    have h := boundary k x y z q e
    by_cases eq : y=z
    · subst z
      have f : finish y y tail = (x,y) := cl
      have a := fromFlat k hk y tail (flatEnd y tail (by rw [f];exact e))
      rw [f] at a
      simp only [miss,if_neg (Ne.symm e),Nat.mul_one] at a
      rw [walk];unfold tail at a;omega
    · have a := boundary k y z v d eq
      rw [walk,walk]
      by_cases u : z=v
      · subst v
        have f : finish z z ((r,s)::l) = (x,y) := cl
        have b := fromFlat k hk z ((r,s)::l) (flatEnd z _ (by rw [f]; exact e))
        omega
      · have b := boundary k z v r s u
        rw [walk];omega
  | [] | [_] | [_,_] => simp at len
#print axioms circleFee
