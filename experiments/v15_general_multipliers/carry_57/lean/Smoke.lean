import Transfer
open Multiplication ShortestBFS Transfer
private def trial : Nat × Nat × Nat :=
  let a := Arbitrary.mulMachine 2 2 (by decide)
  let u := horizon 2 2 1
  let s := score a (radix 2 u) u (initial a ⟨0,by decide⟩ ⟨0,by decide⟩)
  (u, Nat.log2 s, u - Nat.log2 s / width 2 u)
#eval trial
