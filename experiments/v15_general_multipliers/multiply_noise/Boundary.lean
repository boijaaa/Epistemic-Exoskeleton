import ForcedInput
import Return
import Paths
import MersenneLower
namespace Multiply.ExactTest

/-- This obstruction test uses neither the previous one-digit upper bound
    nor native finite certificates. -/
theorem graphIff (b m k D : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) (lo : b^D < m) :
    (¬successful hb hm k (base b m k)) ↔
    ∀ w, balanced hb hm k w →
      w.take (2*k+D) = Force.forced hb hm (initial hm) (2*k+D) →
      ∃ G, splitPath (machine hb hm) G (initial hm) w ∧
        cost hb (machine hb hm) G (initial hm) w ≤ 2*k := by
  rw [shortage hb hm k D hk lo]
  simp only [Force.take_iff hb hm cop,obstruction]

/-- For binary, the early return in the forced segment implies
    strict insufficiency at k=1. No converse is assumed. -/
theorem earlyReturn {m D : Nat} (hm : 2 ≤ m) (lo : 2^D<m)
    (j : Nat) (hj : 1 ≤ j) (l : j ≤ D+1) (p : m ∣ 2^j-1) :
    ∀ w, robust (machine (by decide : 2 ≤ 2) hm) (initial hm) w 1 →
     6*m+1 ≤ w.length := by
  intro w h
  have e := (Force.return_iff (by decide : 2 ≤ 2) hm 1 D (by decide) lo w h j (by omega)).mpr p
  have eq := (Force.binary_return hm 1 D (by decide) lo w h j hj l).mp e
  have two : 2 ≤ D+1 := by
    by_cases q : D=0
    · subst D;have z := eq.2;change m+1=2 at z; omega
    · omega
  exact LoopRivals.strictMersenne hm two eq.2 w h
#print axioms graphIff
#print axioms earlyReturn
end Multiply.ExactTest
