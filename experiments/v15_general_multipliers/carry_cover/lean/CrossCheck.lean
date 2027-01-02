import Transfer
import Boundary
import Certificate

namespace Check
open Multiplication ShortestBFS

def goal12 := EnoughByAnswer (times 12 10 (by decide) (by decide)) ⟨0,by decide⟩

/-- The two endpoints, using the old certified example and the parity bound. -/
theorem endpoints : ∃ n, Shortest goal12 n ∧ (n = 184 ∨ n = 185) := by
  obtain ⟨n,hn⟩ := Arbitrary.shortest_exists goal12 185 Examples.upper12_10
  obtain ⟨w,hw,ok⟩ := hn.2
  have low := CarryBounds.lower10 12 (by decide) w ok
  obtain ⟨x,hx,ex⟩ := Examples.upper12_10
  have up := hn.1 x ex
  exact ⟨n,hn,by omega⟩

def actual := times 12 10 (by decide) (by decide)
def value12 := Transfer.score actual (Transfer.radix 12 185) 185
  (initial actual ⟨0,by decide⟩ ⟨0,by decide⟩)

/-- An exact criterion. It does not evaluate the integer on the right. -/
theorem criterion : Shortest goal12 184 ↔ Transfer.radix 12 185 ≤ value12 := by
  have hB : 0 < Transfer.radix 12 185 := Nat.pow_pos (by decide)
  constructor
  · intro h
    have h1 := (Transfer.sandwich actual _ ⟨0,by decide⟩ ⟨0,by decide⟩ hB
      (L:=184) (U:=185) h (by decide)).1
    rw [show 185-184=1 from rfl,Nat.pow_one] at h1
    exact h1
  · intro h
    obtain ⟨n,hn,hc⟩ := endpoints
    rcases hc with rfl|rfl
    · exact hn
    · have h1 := (Transfer.sandwich actual _ ⟨0,by decide⟩ ⟨0,by decide⟩ hB
        (L:=185) (U:=185) hn (by decide)).2
      rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at h1
      exact (Nat.not_lt_of_le (Nat.le_trans h h1) (Transfer.branches_lt_radix 12 185)).elim

theorem exactAtTwo : Transfer.lengthAt (b:=2) (m:=2) (by decide) (by decide) 1 = 6 := by
  have he := Transfer.lengthAt_correct (b:=2) (m:=2) (by decide) (by decide) (k:=1) (by decide)
  obtain ⟨u,hu,h⟩ := he.2
  obtain ⟨v,hv,h'⟩ := binary_twice.2
  have h1 := he.1 v h'
  have h2 := binary_twice.1 u h
  omega
#print axioms endpoints
#print axioms criterion
#print axioms exactAtTwo
end Check
