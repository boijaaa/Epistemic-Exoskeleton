import Lift
namespace Multiply.C11_2
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem hb : 2 ≤ 11 := by decide
theorem hm : 2 ≤ 2 := by decide
def X : List (Row 11 2) := [(0, 5),(0, 5)]
def Y : List (Row 11 2) := [(0, 1),(0, 7),(1, 6),(1, 9),(1, 2),(0, 4),(0, 0),(0, 9),(1, 8),(1, 3),(0, 3),(0, 10),(1, 0),(0, 0),(0, 8),(1, 10),(1, 1),(0, 6),(1, 5),(1, 7),(1, 4),(0, 2),(0, 8),(1, 9),(1, 1),(0, 4),(0, 10),(1, 5),(1, 6),(1, 8),(1, 2),(0, 3),(0, 9),(1, 7),(1, 3),(0, 2),(0, 7),(1, 4),(0, 1),(0, 6),(1, 10),(1, 0)]
theorem grow : Growth (machine hb hm) true (0,5) (1,0) X Y 1 := by native_decide
def B1 : List (Row 11 2) := [(0, 5),(0, 5),(0, 2),(0, 9),(1, 9),(1, 3),(0, 4),(0, 1),(0, 8),(1, 5),(1, 8),(1, 4),(0, 3),(0, 0),(0, 10),(1, 1),(0, 7),(1, 7),(1, 6),(1, 10),(1, 2),(0, 6),(1, 0),(0, 5),(0, 0),(0, 9),(1, 8),(1, 3),(0, 3),(0, 10),(1, 0),(0, 1),(0, 7),(1, 6),(1, 9),(1, 2),(0, 4),(0, 0),(0, 8),(1, 10),(1, 1),(0, 6),(1, 5),(1, 7),(1, 4),(0, 2),(0, 8),(1, 9),(1, 1),(0, 4),(0, 10),(1, 5),(1, 6),(1, 8),(1, 2),(0, 3),(0, 9),(1, 7),(1, 3),(0, 2),(0, 7),(1, 4),(0, 1),(0, 6),(1, 10),(1, 0)]
theorem base1 : Seed (machine hb hm) true (0,5) (1,0) X Y B1 1 := by native_decide
theorem result (k : Nat) (hk : 1 ≤ k) : Exact 11 2 k hb hm := by
  let n := (k-1)/1
  have casesK : k=1+n*1 := by unfold n;omega
  have h := casesK
  · rw [h];exact family hb hm (by decide) _ _ _ rfl _ _ _ _ _ grow base1 n
#print axioms result
