import No18

namespace Multiply.BinaryObstruction
namespace Collision

/-- Only the successor of (carry 1, input 0) is changed, from 0 to 2. -/
def rival := (makeTest 0 1 1 0 0 1 0 1 2 2 1 2 []).1
def input : W := [0,0,0,1,0,1,1,0,0,1,1,0,1,1,1,1,0,0]
def seen : W := [0,0,0,1,1,1,1,0,1,1,0,0,0,1,1,1,0,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ambiguity :
    (∀ c x, (trace T 0 input).count (c,x)=3) ∧
    run T 0 input = [0,0,0,1,1,1,0,0,1,1,0,0,0,1,1,1,0,1] ∧
    run rival 0 input = [0,0,0,1,1,1,1,0,1,1,1,0,0,1,1,1,0,1] ∧
    distance (run T 0 input) seen = 1 ∧ distance (run rival 0 input) seen = 1 ∧
    run T 0 [0,1,0,0,0] ≠ run rival 0 [0,1,0,0,0] := by decide

#print axioms ambiguity
end Collision
end Multiply.BinaryObstruction
