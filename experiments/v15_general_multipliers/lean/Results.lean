import Low
import Exact
import FlowCirculation
import Hall
import ShortestBFS

/-!
  The same minimum is obtained by bounded search, by the minimum-cost
  circulation for a single-digit multiplier, and, in the large-base
  regime, by maximizing the number of groups. The explicit formulas are
  equations for that minimum. No evaluation of the search is needed.
-/
namespace Length
open Multiplication

variable {b m : Nat}

def identifies (b m : Nat) (hb : 2 ≤ b) : List (Fin b) → Prop :=
  if hm : 2 ≤ m then EnoughByAnswer (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩
  else EnoughByAnswer (AllBases.simple b m hb) ⟨0,by decide⟩

def minimum (b m : Nat) (hb : 2 ≤ b) : Nat :=
  if hm : 2 ≤ m then ShortestBFS.exactLength b m hb hm else b

theorem correct (b m : Nat) (hb : 2 ≤ b) :
    Shortest (identifies b m hb) (minimum b m hb) := by
  by_cases hm : 2 ≤ m
  · rw [identifies,dif_pos hm,minimum,dif_pos hm]
    exact ShortestBFS.exact_correct _ _ hb hm
  rw [identifies,dif_neg hm,minimum,dif_neg hm]
  exact AllBases.times01 _ _ hb (by omega)

theorem compare {hb : 2 ≤ b} {hm : 2 ≤ m} {h : m ≤ b} {n : Nat}
    (hs : Shortest (EnoughByAnswer (times b m (by omega) h) ⟨0,by omega⟩) n) :
    minimum b m hb = n := by
  have e := correct b m hb
  rw [identifies,dif_pos hm,Arbitrary.same_as_times _ (by omega) h] at e
  obtain ⟨u,hu,eu⟩ := hs.2
  obtain ⟨v,hv,ev⟩ := e.2
  have := e.1 u eu
  have := hs.1 v ev
  omega

/-- All b and all single-digit m through ten. For even b and m=10,
    size is the lower endpoint of an interval of width one. -/
def size (b : Nat) : Nat → Nat
  | 0 | 1 => b
  | 2 => 3*b
  | 3 => 9*b/2
  | 4 => 6*b
  | 5 => (15*b+1)/2
  | 6 => 9*b+1
  | 7 => (21*b+1)/2+1
  | 8 => 12*b+2
  | 9 => 27*b/2+3
  | _ => 15*b+4

theorem through_ten (hb : 2 ≤ b) (h : m < b) (v : m ≤ 10) :
    minimum b m hb = size b m ∨
    (m = 10 ∧ b % 2 = 0 ∧ minimum b m hb = size b m + 1) := by
  have u : m≤1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨ m=10 := by omega
  rcases u with h'|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [minimum,dif_neg (show ¬2≤m by omega)]
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> exact Or.inl rfl
  · exact Or.inl (compare (hm := by decide) (AllBases.times2 b h))
  · exact Or.inl (compare (hm := by decide) (times3 b h))
  · exact Or.inl (compare (hm := by decide) (times4 b h))
  · exact Or.inl (compare (hm := by decide) (AllBases.times5 b h))
  · exact Or.inl (compare (hm := by decide) (AllBases.times6 b h))
  · exact Or.inl (compare (hm := by decide) (AllBases.times7 b h))
  · exact Or.inl (compare (hm := by decide) (AllBases.times8 b h))
  · exact Or.inl (compare (hm := by decide) (AllBases.times9 b h))
  by_cases odd : b % 2 = 1
  · exact Or.inl (compare (hm := by decide) (AllBases.times10_odd b h odd))
  have even : b%2=0 := by omega
  obtain ⟨L,s,lo|hi⟩ := AllBases.times10_even b h even
  · exact Or.inl ((compare (hm := by decide) s).trans lo)
  · exact Or.inr ⟨rfl,even,(compare (hm := by decide) s).trans hi⟩

theorem flow (hb : 2 ≤ b) (hm : 2 ≤ m) (h : m ≤ b) :
    ∃ q, Flow.Cost hm h q ∧ (∀ v, Flow.Cost hm h v → q ≤ v) ∧
      minimum b m hb = 1 + m*b + q := by
  obtain ⟨q,c,o,s⟩ := Flow.minimum_circulation hm h
  exact ⟨q,c,o,compare (hm := hm) s⟩

theorem groups (hb : 2 ≤ b) (hm : 9 ≤ m) (h : 64*m*m ≤ b) :
    ∃ G, Flow.GroupCount b m G ∧ (∀ t, Flow.GroupCount b m t → t ≤ G) ∧
      minimum b m hb = 1+2*m*b-G := by
  obtain ⟨G,c,o,s⟩ := Coverage.maximum_formula hm h
  exact ⟨G,c,o,compare (hm := by omega) s⟩

#print axioms correct
#print axioms through_ten
#print axioms flow
#print axioms groups
end Length
