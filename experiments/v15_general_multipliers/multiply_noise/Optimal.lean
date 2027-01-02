import Join
import Through
import Exists

namespace Multiply

/-- A single input of optimal length identifies multiplication in the presence
    of at most k substitutions. The final carry is not observed. -/
theorem exactCoprime (b m k : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (cop : Nat.gcd b m = 1) (hk : 1 ≤ k) : Exact b m k hb hm := by
  by_cases small : b ≤ 11
  · exact through11 b m k hb hm lt cop hk small
  · exact largeExact b m k hb hm lt cop hk (by omega)

/-- The characterization includes the failure of *any* finite input
    for a nontrivial common divisor. -/
theorem shortestIff (b m k : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (hk : 1 ≤ k) :
    Exact b m k hb hm ↔ Nat.gcd b m = 1 := by
  constructor
  · rintro ⟨⟨w,_,h⟩,_⟩
    exact (iff_coprime hb hm lt k hk).mp ⟨w,h⟩
  · intro cop
    exact exactCoprime b m k hb hm lt cop hk

/-- Characterization at any length budget, with no assumptions on coprimality. -/
theorem withinBudget (b m k n : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (hk : 1 ≤ k) :
    (∃ w : List (Fin b), w.length ≤ n ∧ robust (machine hb hm) ⟨0,by omega⟩ w k) ↔
      Nat.gcd b m = 1 ∧ (2*k+1)*b*m ≤ n := by
  constructor
  · rintro ⟨w,h,r⟩
    exact ⟨(iff_coprime hb hm lt k hk).mp ⟨w,r⟩, Nat.le_trans (lower hb hm lt w k r) h⟩
  · rintro ⟨cop,s⟩
    obtain ⟨w,l,r⟩ := (exactCoprime b m k hb hm lt cop hk).1
    exact ⟨w,by rw [l];exact s,r⟩

#print axioms largeExact
#print axioms through11
#print axioms exactCoprime
#print axioms shortestIff
#print axioms withinBudget
end Multiply
