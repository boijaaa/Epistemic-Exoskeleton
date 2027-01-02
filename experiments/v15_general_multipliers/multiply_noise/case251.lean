import GridCheck
namespace Multiply.Verifier.case251
def w : List (Fin 2) := [1,1,0,0,0,0,1,0,0,0,1,1,0,1,1,0,0,1,1,1,0,1,1,1,1,0,0,1,0,0]
def names (i : Fin 5) : Fin 5 :=
  if i=0 then 0 else if i=1 then 3 else if i=2 then 1 else if i=3 then 2 else 4
theorem certified :
    check (machine (by decide : 2 ≤ 2) (by decide : 2 ≤ 5)) names w 0 0 1
      (fun _ _ => none) 2 true = true := by native_decide
#print axioms certified
end Multiply.Verifier.case251
