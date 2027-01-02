import Split
namespace Multiply.Verifier
open ExactTest
variable {b m : Nat}

/-- Each discovered row stores a successor and the remaining penalties for
    every possible output. The shared minimum has already been charged. -/
abbrev Cell (b m : Nat) := Option (Fin m × (Fin b → Nat))
abbrev Grid (b m : Nat) := Fin m → Fin b → Cell b m
def lossAt (v : Cell b m) (y : Fin b) := match v with
  | none => 0
  | some (_,p) => p y
def bill (v : Cell b m) (y : Fin b) := if lossAt v y=0 then 0 else 1
def pay (v : Cell b m) (y : Fin b) (a : Fin b) :=
  lossAt v a + (if a=y then 0 else 1) - bill v y
def put (A : Grid b m) (t : Fin m) (x : Fin b) (v : Cell b m) : Grid b m :=
  fun i j => if i=t ∧ j=x then v else A i j

def allowed (v : Cell b m) (n : Nat) (a : Fin m) : Prop :=
  match v with
  | none => a.val ≤ n
  | some (j,_) => a=j

def branches (v : Cell b m) (n : Nat) (p : Fin m → Bool) : Bool :=
  match v with
  | none => decide (∀ j, j.val ≤ n → p j=true)
  | some (j,_) => p j

theorem branch_ok (v : Cell b m) (n : Nat) (p : Fin m → Bool)
    (ok : branches v n p = true) (a) (h : allowed v n a) : p a=true := by
  cases v with
  | none => exact of_decide_eq_true ok a h
  | some v => cases v; cases h;exact ok

/-- Canonical first-occurrence naming. The words consume a budget of r
    errors. good records whether the path matched the proposed naming so far. -/
def check (M : Machine b m) (name : Fin m → Fin m) :
    List (Fin b) → Fin m → Fin m → Nat → Grid b m → Nat → Bool → Bool
| [],s,t,_,_,_,good => good && decide (t=name s)
| x::w,s,t,n,A,r,good =>
  let v := A t x
  let y := M.out s x
  let d := bill v y
  if d>r then true else
  branches v n (fun a => check M name w (M.step s x) a (max n (a.val+1))
    (put A t x (some (a,pay v y))) (r-d) (good && decide (t=name s)))

def totalDue (A : Grid b m) (N : Machine b m) (f : Fin m → Fin m) :=
  total m fun i => total b fun j => lossAt (A i j) (N.out (f i) j)

def extendsOn (n : Nat) (f g : Fin m → Fin m) := ∀ i, i.val<n → g i=f i

def rel (A : Grid b m) (N : Machine b m) (n : Nat) (f : Fin m → Fin m) :=
  ∀ i x j p, A i x=some (j,p) → i.val<n ∧ j.val<n ∧ N.step (f i) x = f j
end Multiply.Verifier
