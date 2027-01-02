import Minimum
import FastCheck
import MersenneLower
import case251
import case271
import case341
namespace Multiply.ExactTest
open Verifier

theorem witness_eq {b m : Nat} (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (hk : 1 ≤ k)
    (name : Fin m → Fin m) (w : List (Fin b)) (n : Nat) (len : w.length=n)
    (vis : ∀ c x, 2*k+1 ≤ (trace (machine hb hm) (initial hm) w).count (c,x))
    (ok : check (machine hb hm) name w (initial hm) (initial hm) 1
      (fun _ _ => none) (2*k) true=true)
    (lb : ∀ v, robust (machine hb hm) (initial hm) v k → n ≤ v.length) :
    answer b m k = some n := by
  apply (answer_iff hb hm k n hk).mpr
  refine ⟨⟨w,len,Verifier.certified hb hm k name w vis ok⟩,?_⟩
  rintro j ⟨v,rfl,h⟩
  exact lb v h

theorem binaryFive : answer 2 5 1 = some 30 :=
  witness_eq (by decide) (by decide) 1 (by decide) case251.names case251.w 30 rfl
    (by native_decide) case251.certified (fun v => wideLower _ _ v 1)

theorem binarySeven : answer 2 7 1 = some 43 :=
  witness_eq (by decide) (by decide) 1 (by decide) case271.names case271.w 43 rfl
    (by native_decide) case271.certified (fun v h =>
      LoopRivals.strictMersenne (by decide : 2 ≤ 7) (by decide : 2 ≤ 3) (by decide) v h)

theorem ternaryFour : answer 3 4 1 = some 36 :=
  witness_eq (by decide) (by decide) 1 (by decide) case341.names case341.w 36 rfl
    (by native_decide) case341.certified (fun v => wideLower _ _ v 1)
#print axioms binaryFive
#print axioms binarySeven
#print axioms ternaryFour
end Multiply.ExactTest
