import GridCheck
namespace Multiply.Verifier.case341
def w : List (Fin 3) := [2,0,2,1,1,2,1,2,0,1,0,1,2,1,0,1,1,2,2,0,2,2,1,2,2,0,0,0,1,1,0,0,2,1,0,0]
def names (i : Fin 4) : Fin 4 :=
  if i=0 then 0 else if i=1 then 3 else if i=2 then 1 else 2
theorem certified :
    check (machine (by decide : 2 ≤ 3) (by decide : 2 ≤ 4)) names w 0 0 1
      (fun _ _ => none) 2 true = true := by native_decide
#print axioms certified
end Multiply.Verifier.case341
