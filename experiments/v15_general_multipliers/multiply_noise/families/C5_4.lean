import Lift
namespace Multiply.C5_4
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem hb : 2 ≤ 5 := by decide
theorem hm : 2 ≤ 4 := by decide
def X : List (Row 5 4) := [(0, 1),(0, 1)]
def Y : List (Row 5 4) := [(0, 2),(1, 1),(1, 3),(2, 1),(1, 2),(1, 4),(3, 0),(0, 0),(0, 3),(2, 4),(3, 2),(2, 0),(0, 4),(3, 1),(1, 0),(0, 0),(0, 2),(1, 4),(3, 1),(1, 1),(1, 2),(1, 3),(2, 3),(2, 2),(2, 3),(2, 0),(0, 3),(2, 2),(2, 4),(3, 3),(3, 4),(3, 3),(3, 2),(2, 1),(1, 0),(0, 4),(3, 4),(3, 0)]
theorem grow : Growth (machine hb hm) true (0,1) (3,0) X Y 1 := by native_decide
def B1 : List (Row 5 4) := [(0, 1),(0, 1),(0, 3),(2, 3),(2, 4),(3, 4),(3, 2),(2, 2),(2, 1),(1, 3),(2, 0),(0, 0),(0, 4),(3, 0),(0, 1),(0, 0),(0, 3),(2, 4),(3, 2),(2, 0),(0, 4),(3, 1),(1, 2),(1, 1),(1, 4),(3, 3),(3, 1),(1, 0),(0, 2),(1, 0),(0, 0),(0, 2),(1, 1),(1, 3),(2, 1),(1, 2),(1, 4),(3, 0),(0, 2),(1, 4),(3, 1),(1, 1),(1, 2),(1, 3),(2, 3),(2, 2),(2, 3),(2, 0),(0, 3),(2, 2),(2, 4),(3, 3),(3, 4),(3, 3),(3, 2),(2, 1),(1, 0),(0, 4),(3, 4),(3, 0)]
theorem base1 : Seed (machine hb hm) true (0,1) (3,0) X Y B1 1 := by native_decide
theorem result (k : Nat) (hk : 1 ≤ k) : Exact 5 4 k hb hm := by
  let n := (k-1)/1
  have casesK : k=1+n*1 := by unfold n;omega
  have h := casesK
  · rw [h];exact family hb hm (by decide) _ _ _ rfl _ _ _ _ _ grow base1 n
#print axioms result
