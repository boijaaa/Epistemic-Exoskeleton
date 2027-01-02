import Lengths
namespace Multiply
/-- A successful single example for base 12 and multiplier 5 exists at
    exactly the lengths 180 and above when k=1. -/
theorem base12x5 (n : Nat) :
    (∃ w : List (Fin 12), w.length = n ∧
       robust (machine (by decide : 2 ≤ 12) (by decide : 2 ≤ 5)) 0 w 1) ↔ 180 ≤ n := by
  have t := feasibleLength 12 5 1 n (by decide) (by decide) (by decide) (by decide)
  exact t.trans (and_iff_right (by decide))

example : ¬ ∃ w : List (Fin 12), w.length = 179 ∧
    robust (machine (by decide : 2 ≤ 12) (by decide : 2 ≤ 5)) 0 w 1 :=
  fun h => (by decide : ¬ 180 ≤ 179) ((base12x5 179).mp h)
example : ∃ w : List (Fin 12), w.length = 180 ∧
    robust (machine (by decide : 2 ≤ 12) (by decide : 2 ≤ 5)) 0 w 1 :=
  (base12x5 180).mpr (by decide)

/-- n may be arbitrarily large, k is positive. -/
example (k : Nat) (hk : 1 ≤ k) :
    ¬ ∃ w : List (Fin 12), robust (machine (by decide : 2 ≤ 12) (by decide : 2 ≤ 10)) 0 w k :=
  fun h => (by decide : Nat.gcd 12 10 ≠ 1)
    ((iff_coprime (by decide) (by decide) (by decide) k hk).mp h)

/-- Decimal multiplication by seven tolerating one hundred substitutions. -/
example : ∃ w : List (Fin 10), w.length = 14070 ∧
    robust (machine (by decide : 2 ≤ 10) (by decide : 2 ≤ 7)) 0 w 100 :=
  (feasibleLength 10 7 100 14070 (by decide) (by decide) (by decide) (by decide)).mpr
    (by decide)
end Multiply
