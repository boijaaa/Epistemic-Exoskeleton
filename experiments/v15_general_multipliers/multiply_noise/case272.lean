import GridCheck
namespace Multiply.Verifier.case272
def w : List (Fin 2) := [1,0,0,1,0,0,0,0,1,0,1,1,1,0,1,0,1,0,0,1,0,1,0,0,1,1,1,1,0,0,1,0,1,1,0,1,1,1,1,0,1,1,1,1,1,0,1,0,0,1,1,1,0,0,0,0,1,1,0,1,0,0,0,0,1,1,0,0,0,0]
def names (i : Fin 7) : Fin 7 :=
  if i=0 then 0 else if i=1 then 2 else if i=2 then 6 else if i=3 then 1 else if i=4 then 3 else if i=5 then 4 else 5
theorem certified :
    check (machine (by decide : 2 ≤ 2) (by decide : 2 ≤ 7)) names w 0 0 1
      (fun _ _ => none) 4 true = true := by native_decide
#print axioms certified
end Multiply.Verifier.case272
