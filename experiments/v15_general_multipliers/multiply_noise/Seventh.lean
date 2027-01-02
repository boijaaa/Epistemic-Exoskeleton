import Results
import case272
namespace Multiply.ExactTest
open Verifier
theorem binarySevenTwo : answer 2 7 2 = some 70 :=
  witness_eq (by decide) (by decide) 2 (by decide) case272.names case272.w 70 rfl
    (by native_decide) case272.certified (fun v => wideLower _ _ v 2)
#print axioms binarySevenTwo
end Multiply.ExactTest
