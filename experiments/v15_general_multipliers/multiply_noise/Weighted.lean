import Std
namespace Multiply
-- A row has k copies of each of two symbols and one of a third.
def miss (x y : Bool) : Nat := if x = y then 0 else 1
def fee (k : Nat) (x y z q : Bool) := k * miss x q + k * miss y q + miss z q
theorem boundary (k : Nat) (x y z q : Bool) (h : x ≠ y) : k ≤ fee k x y z q := by
  cases x <;> cases y <;> cases z <;> cases q <;> simp_all [fee,miss]
theorem extra (k : Nat) (hk : 1 ≤ k) (x y z q : Bool) (h : x ≠ z) : 1 ≤ fee k x y z q := by
  cases x <;> cases y <;> cases z <;> cases q <;> simp_all [fee,miss] <;> omega

-- Count changes and changes over two places on the cycle.
def walk (k : Nat) (x y : Bool) : List (Bool × Bool) → Nat
| [] => 0
| (z,q)::w => fee k x y z q + walk k y z w
def finish (x y : Bool) : List (Bool × Bool) → Bool × Bool
| [] => (x,y)
| (z,_)::w => finish y z w
theorem segment (k : Nat) (x y : Bool) (w : List (Bool × Bool)) :
    k * miss x (finish x y w).1 ≤ walk k x y w := by
  induction w generalizing x y with
  | nil => simp [walk,finish,miss]
  | cons a w ih =>
    obtain ⟨z,q⟩ := a
    simp only [finish,walk]
    by_cases e : x = y
    · subst x; have := ih y z; omega
    · have h := boundary k x y z q e
      unfold miss; split <;> omega

-- Starting at the end of a run of at least two equal colors.
theorem cyclic (k : Nat) (hk : 1 ≤ k) (x z v q t : Bool) (w : List (Bool × Bool))
    (diff : x ≠ z) (cl : (finish z v w).1 = x) :
    2*k+1 ≤ walk k x x ((z,q)::(v,t)::w) := by
  have e := extra k hk x x z q diff
  have g := boundary k x z v t diff
  have h := segment k z v w
  rw [cl,miss,if_neg (Ne.symm diff),Nat.mul_one] at h
  simp only [walk]
  omega
theorem alternating (k : Nat) (hk : 1 ≤ k) (x v q t u : Bool) (w : List (Bool × Bool)) :
    2*k+1 ≤ walk k x (!x) ((x,q)::(!x,t)::(v,u)::w) := by
  have e := boundary k x (!x) x q (by cases x <;> decide)
  have g := boundary k (!x) x (!x) t (by cases x <;> decide)
  have h := boundary k x (!x) v u (by cases x <;> decide)
  simp only [walk]; omega
#print axioms cyclic
#print axioms alternating
