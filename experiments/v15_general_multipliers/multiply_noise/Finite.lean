import Lower
namespace Multiply
abbrev M := Machine 3 2
abbrev W := List (Fin 3)
def T : M := machine (by decide) (by decide)
def P : W := [1,1]
def A : W := [0,2,2,0,0,2,1,1,2,0]
def Z : W := [0,1,2,0,0,0,2,0,2,1,2,2,1,2,1,0]
def rep (w : W) : Nat → W
| 0 => []
| n+1 => w ++ rep w n
def exampleW (k : Nat) := rep P k ++ (rep A (k-1) ++ Z)
def lastS (N : M) (c : Fin 2) : W → Fin 2
| [] => c
| x::xs => lastS N (N.step c x) xs
def loss (N : M) (c : Fin 2) (w : W) := distance (run N c w) (run T 0 w)
def u (N : M) := lastS N 0 P
def v (N : M) := lastS N (u N) A
def t (N : M) := lastS N (v N) A
def valid (N : M) : Bool :=
  let p := loss N 0 P
  let q := loss N (u N) P
  let a := loss N (u N) A
  let d := loss N (v N) A
  let e := loss N (t N) A
  decide (lastS N (u N) P = u N ∧ lastS N (t N) A = v N ∧
    3 ≤ p + loss N (u N) Z ∧ 5 ≤ p+q+a+loss N (v N) Z ∧
    7 ≤ p+2*q+a+d+loss N (t N) Z ∧ 4 ≤ 2*q+d+e)
def tab (i j k l n p : Fin 6) (c : Fin 2) (x : Fin 3) :=
  if c = 0 then if x = 0 then i else if x = 1 then j else k
  else if x = 0 then l else if x = 1 then n else p
def make (i j k l n p : Fin 6) : M where
  out c x := ⟨(tab i j k l n p c x).val%3,by omega⟩
  step c x := ⟨(tab i j k l n p c x).val/3,by omega⟩
def same (N : M) : Prop := ∀ c x, N.out c x = T.out c x ∧ N.step c x = T.step c x
instance (N : M) : Decidable (same N) := by unfold same; infer_instance
theorem finite : ∀ i j k l n p, same (make i j k l n p) ∨ valid (make i j k l n p) = true := by
  native_decide
