import Upper5
import Upper6
import Upper7
import Upper8
import Upper9
import Upper10
import Eleven

/-!
For the original EnoughByAnswer problem, every single-digit multiplier
from five to nine has the following exact length. For ten we prove the
exact odd-base result and a one-digit interval in even bases.
-/
namespace AllBases
open Multiplication

theorem times5 (b : Nat) (h : 5<b) :
    Shortest (EnoughByAnswer (times b 5 (by decide) (by omega)) ⟨0,by decide⟩)
      ((15*b+1)/2) :=
  ⟨CarryBounds.lower5 b (by omega),Seed.upper5 b h⟩

#print axioms times5

theorem times6 (b : Nat) (h : 6<b) :
    Shortest (EnoughByAnswer (times b 6 (by decide) (by omega)) ⟨0,by decide⟩)
      (9*b+1) :=
  ⟨CarryBounds.lower6 b (by omega),Seed.upper6 b h⟩

#print axioms times6

theorem times7 (b : Nat) (h : 7<b) :
    Shortest (EnoughByAnswer (times b 7 (by decide) (by omega)) ⟨0,by decide⟩)
      ((21*b+1)/2+1) :=
  ⟨CarryBounds.lower7 b (by omega),Seed.upper7 b h⟩

#print axioms times7

theorem times8 (b : Nat) (h : 8<b) :
    Shortest (EnoughByAnswer (times b 8 (by decide) (by omega)) ⟨0,by decide⟩)
      (12*b+2) :=
  ⟨CarryBounds.lower8 b (by omega),Seed.upper8 b h⟩

#print axioms times8

theorem times9 (b : Nat) (h : 9<b) :
    Shortest (EnoughByAnswer (times b 9 (by decide) (by omega)) ⟨0,by decide⟩)
      (27*b/2+3) :=
  ⟨CarryBounds.lower9 b (by omega),Seed.upper9 b h⟩

#print axioms times9

theorem times10_odd (b : Nat) (h : 10<b) (odd : b%2 = 1) :
    Shortest (EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩)
      (15*b+4) := by
  refine ⟨CarryBounds.lower10 b (by omega),?_⟩
  simpa [Seed.size10,odd] using Seed.upper10 b h

theorem times10_even (b : Nat) (h : 10<b) (even : b%2 = 0) :
    ∃ L, Shortest (EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩) L ∧
    (L = 15*b+4 ∨ L = 15*b+5) := by
  have ok := Seed.upper10 b h
  obtain ⟨L,s⟩ := Arbitrary.shortest_exists _ _ ok
  obtain ⟨w,hw,hx⟩ := s.2
  obtain ⟨v,hv,hy⟩ := ok
  have lo := CarryBounds.lower10 b (by omega) w hx
  have hi := s.1 _ hy
  simp [Seed.size10,even] at hv
  exact ⟨_,s,by omega⟩

#print axioms times10_odd
#print axioms times10_even
end AllBases
