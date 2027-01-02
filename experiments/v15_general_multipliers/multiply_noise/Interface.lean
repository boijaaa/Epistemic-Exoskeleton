import Index
import Blueprint
namespace Multiply
variable {b m : Nat}
structure Design (M : Machine b m) (k : Nat) (j : Fin m) (remv : Prop) (P : Row b m) where
  p : Fin b
  a : Fin b
  d : Fin b
  c : Fin b
  F : Row b m
  B : Row b m
  s : List (Row b m × Fin b)
  cl : finalPair a d s = (c,p)
  len : 1 ≤ s.length
  nd : (a::d::s.map Prod.snd).Nodup
  digits : ∀ x, x ∈ a::d::s.map Prod.snd ↔ ¬(remv ∧ x=P.2)
  pc : p ∈ s.map Prod.snd
  cc : c ∈ s.map Prod.snd
  cp : c ≠ p
  nr : (F::B::s.map Prod.fst).Nodup
  rows : ∀ x, x ∈ F::B::s.map Prod.fst ↔ rowOut M x = j ∧ ¬(remv ∧ x=P)
  nf : F.1 ≠ j
  nb : B.1 ≠ j
  avoid : ∀ r, (r,r) ∉ expand j (ring k a d s)
