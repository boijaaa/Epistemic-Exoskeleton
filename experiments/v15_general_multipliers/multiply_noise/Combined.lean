import Universal
import Boundary
import Seventh
import Nineteen
import ProbeSharp
namespace Multiply.ExactTest

theorem binaryThree : answer 2 3 1 = some 19 := by
  apply (answer_iff (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) 1 _ (by decide)).mpr
  refine ⟨⟨Binary.w19,rfl,Binary.good19⟩,?_⟩
  rintro j ⟨w,rfl,h⟩
  exact LoopRivals.strictMersenne (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) (by decide) w h

theorem wideCase {b m k n : Nat} (hb : 2 ≤ b) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (h : b ≤ m) (cop : Nat.gcd b m=1) (r : answer b m k=some n) :
    minimum b m k=some n := by
  simpa only [minimum,if_pos (show 2 ≤ b ∧ 1 ≤ m ∧ 1 ≤ k ∧ Nat.gcd b m=1 from
    ⟨hb,by omega,hk,cop⟩),if_neg (Nat.not_lt.mpr h)] using r

theorem examples :
    minimum 2 3 1=some 19 ∧ minimum 2 5 1=some 30 ∧
    minimum 2 7 1=some 43 ∧ minimum 2 7 2=some 70 ∧
    minimum 3 4 1=some 36 :=
  ⟨wideCase (by decide) (by decide) (by decide) (by decide) (by decide) binaryThree,
   wideCase (by decide) (by decide) (by decide) (by decide) (by decide) binaryFive,
   wideCase (by decide) (by decide) (by decide) (by decide) (by decide) binarySeven,
   wideCase (by decide) (by decide) (by decide) (by decide) (by decide) binarySevenTwo,
   wideCase (by decide) (by decide) (by decide) (by decide) (by decide) ternaryFour⟩
#print axioms examples
end Multiply.ExactTest
