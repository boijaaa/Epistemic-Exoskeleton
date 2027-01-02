import Lift
namespace Multiply.C7_3
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem hb : 2 ≤ 7 := by decide
theorem hm : 2 ≤ 3 := by decide
def X : List (Row 7 3) := [(0, 2),(0, 2)]
def Y : List (Row 7 3) := [(0, 1),(0, 6),(2, 5),(2, 3),(1, 0),(0, 0),(0, 5),(2, 2),(1, 1),(0, 4),(1, 3),(1, 5),(2, 4),(2, 6),(2, 1),(0, 3),(1, 2),(1, 4),(1, 5),(2, 3),(1, 2),(1, 3),(1, 4),(1, 6),(2, 0),(0, 0),(0, 4),(1, 1),(0, 3),(1, 6),(2, 2),(1, 0),(0, 6),(2, 4),(2, 5),(2, 1),(0, 1),(0, 5),(2, 6),(2, 0)]
theorem grow : Growth (machine hb hm) true (0,2) (2,0) X Y 1 := by native_decide
def B1 : List (Row 7 3) := [(0, 2),(0, 2),(0, 3),(1, 0),(0, 1),(0, 0),(0, 6),(2, 6),(2, 3),(1, 1),(0, 5),(2, 0),(0, 2),(0, 0),(0, 5),(2, 2),(1, 3),(1, 6),(2, 1),(0, 4),(1, 4),(1, 2),(1, 5),(2, 5),(2, 4),(2, 2),(1, 1),(0, 4),(1, 3),(1, 5),(2, 4),(2, 6),(2, 1),(0, 3),(1, 2),(1, 4),(1, 6),(2, 0),(0, 1),(0, 6),(2, 5),(2, 3),(1, 2),(1, 3),(1, 4),(1, 5),(2, 3),(1, 0),(0, 0),(0, 4),(1, 1),(0, 3),(1, 6),(2, 2),(1, 0),(0, 6),(2, 4),(2, 5),(2, 1),(0, 1),(0, 5),(2, 6),(2, 0)]
theorem base1 : Seed (machine hb hm) true (0,2) (2,0) X Y B1 1 := by native_decide
theorem result (k : Nat) (hk : 1 ≤ k) : Exact 7 3 k hb hm := by
  let n := (k-1)/1
  have casesK : k=1+n*1 := by unfold n;omega
  have h := casesK
  · rw [h];exact family hb hm (by decide) _ _ _ rfl _ _ _ _ _ grow base1 n
#print axioms result
