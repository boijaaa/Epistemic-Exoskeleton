import WideEvenGrow
import WideOddGrow
import OddCount
import Start

/-! Digit and representative certificates for §7. The order on odd rows
    in strips.py lists the two sides separately instead of alternating. -/
namespace Wide
open Rigid Strip

def perm (m r : Nat) := if r=0 then 0 else if r≤m/2 then 2*r-1 else 2*(r-m/2)

theorem perm_lt {m : Nat} (r : Nat) (h : r < m) : perm m r < m := by
  unfold perm;split <;> first | omega | (split <;> omega)

theorem perm_inj {m : Nat} (r t : Nat) (_hr : r<m) (_ht : t<m) (e : perm m r = perm m t) :
    r = t := by
  by_cases x : r=0 <;> by_cases y : t=0 <;> by_cases u : r≤m/2 <;> by_cases v : t≤m/2 <;> simp [perm,x,y,u,v] at e <;> omega

def family (m a : Nat) : Shape :=
  if a%2=0 then ev else fun b r => OddStrip.family b (perm m r)

/-- G + loss = m floor(a/2) + 3 for the two tables. -/
def loss (m a : Nat) : Nat :=
  if a%2=0 then
    if m=9 then 5 else 7+((List.range m).map fun r => if r<10 then 0 else r/2-2).foldl (· + ·) 0
  else OddStrip.penalty ((m-2)/2) + OddStrip.penalty ((m-3)/2)

def first (m : Nat) := 2*gap m - 1

def test (m a : Nat) (v : Array Nat) : Bool :=
  let G := v[2]?.getD 0
  let D := fun i => v[3+i]?.getD 0
  let A := fun r => v[3+a+r]?.getD 0
  let s := fun r i => Nat.testBit (v[3+a+m+r]?.getD 0) i
  v.size == 3+a+2*m && v[0]? == some m && v[1]? == some a &&
    G+loss m a == m*(a/2)+3 &&
    testAt (if first m ≤ a then gap m else 0) (family m a) a m G D A s

def parse (line : String) : Array Nat :=
  ((line.splitOn " ").filterMap String.toNat?).toArray

end Wide
