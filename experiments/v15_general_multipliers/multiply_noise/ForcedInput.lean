import Forced
import Index
import Majority
namespace Multiply.Force
open ExactTest
variable {b m : Nat}

def nextHigh (hb : 2 ≤ b) (s : Fin m) : Fin b :=
  ((digits b).find? fun x => (m*x.val+s.val)%b == b-1).getD ⟨0,by omega⟩

private theorem nextHigh_ok (hb : 2 ≤ b) (cop : Nat.gcd b m=1) (s : Fin m) :
    (m*(nextHigh hb s).val+s.val)%b=b-1 := by
  unfold nextHigh
  cases e : (digits b).find? (fun x => (m*x.val+s.val)%b == b-1) with
  | none =>
    obtain ⟨x,h⟩ := wideDigit hb cop s
    exact False.elim ((List.find?_eq_none.mp e x (digit_mem x)) (beq_iff_eq.mpr h))
  | some x => have z := List.find?_some e; exact beq_iff_eq.mp z

/-- Compute the unique input prefix that produces n maximal output digits. -/
def forced (hb : 2 ≤ b) (hm : 2 ≤ m) (s : Fin m) : Nat → List (Fin b)
| 0 => []
| n+1 => nextHigh hb s :: forced hb hm ((machine hb hm).step s (nextHigh hb s)) n

theorem forced_len (hb : 2 ≤ b) (hm : 2 ≤ m) (s : Fin m) (n : Nat) :
    (forced hb hm s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [forced,ih]

theorem take_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1)
    (s : Fin m) (w : List (Fin b)) (n : Nat) :
    maximal (machine hb hm) s w n ↔ w.take n = forced hb hm s n := by
  induction n generalizing s w with
  | zero => simp [maximal,forced]
  | succ n ih =>
    cases w with
    | nil => simp [maximal,forced]
    | cons x w =>
      rw [maximal,List.take_succ_cons,forced,List.cons.injEq]
      constructor
      · rintro ⟨g,h⟩
        have e := mulSame cop s x (nextHigh hb s) g (nextHigh_ok hb cop s)
        subst x
        exact ⟨rfl, (ih _ _).mp h⟩
      · rintro ⟨rfl,h⟩
        exact ⟨nextHigh_ok hb cop s, (ih _ _).mpr h⟩

theorem forced_input (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1)
    (k D : Nat) (hk : 1 ≤ k) (lo : b^D < m)
    (w : List (Fin b)) (h : robust (machine hb hm) ⟨0,by omega⟩ w k) :
    w.take (2*k+D) = forced hb hm ⟨0,by omega⟩ (2*k+D) :=
  (take_iff hb hm cop _ w _).mp (required hb hm k D hk lo w h)

theorem forced_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1)
    (n D : Nat) (hn : 1 ≤ n) (lo : b^D < m) (hi : m ≤ b^(D+1)) (w : List (Fin b)) :
    frontSeparation hb hm (n+1) w ↔ n+D+1 ≤ w.length ∧
    w.take (n+D) = forced hb hm ⟨0,by omega⟩ (n+D) := by
  rw [front_iff hb hm n D hn lo hi w,take_iff hb hm cop]
#print axioms forced_input
#print axioms forced_iff
end Multiply.Force
