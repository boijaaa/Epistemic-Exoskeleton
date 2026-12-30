import OddExtended
import RigidRow

namespace Rigid.OddStrip

def edges (k s d : Nat) : List (List Nat) :=
  if d=1 then [[a s 1]]
  else if d=2 then [[a s 1,a s 2]]
  else if d=3 then [[a s 1,a s 2,b s k],[a s 3]]
  else [[a s 1,a s d],mid k s d]

def strip (n s d : Nat) : Nat → List Nat :=
  if d=0 then row n (a s 4) 0 0 [[a s 1,a s 3],[a s 2]]
  else row n (b s 1) (2*d-1+2*s) (1-s) (edges (n/2) s d)

def family (n r : Nat) : Nat → List Nat :=
  if r=0 then row n 1 1 0 []
  else strip n ((r-1)%2) ((r-1)/2)

theorem family_side (n : Nat) {s d : Nat} (hs : s ≤ 1) :
    family n (side s d) = strip n s d := by
  unfold family side;rw [if_neg (by omega),show (2*d+1+s-1)%2=s by omega,
    show (2*d+1+s-1)/2=d by omega]

end Rigid.OddStrip
