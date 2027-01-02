import Minimum
import Classification
import ForcedInput
import Return
import MersenneLower
namespace Multiply.ExactTest

/-- Use the proved one-digit formula immediately, and the finite transition
    and quota decision for multipliers with more digits. -/
def minimum (b m k : Nat) : Option Nat :=
  if 2 ≤ b ∧ 1 ≤ m ∧ 1 ≤ k ∧ Nat.gcd b m=1 then
    if m<b then some (base b m k) else answer b m k
  else none

def attainable {b m : Nat} (hb : 2 ≤ b) (hm : 1 ≤ m) (k n : Nat) :=
  ∃ w : List (Fin b), w.length = n ∧ robust (positiveMachine hb hm) ⟨0,by omega⟩ w k

theorem allLengths (b m k n : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    attainable hb hm k n ↔ ∃ L, minimum b m k=some L ∧ L ≤ n := by
  by_cases small : m<b
  · unfold attainable
    rw [classification b m k n hb hm small hk]
    by_cases cop : Nat.gcd b m=1 <;> simp [minimum,hb,hm,hk,small,cop,base]
  · have two : 2 ≤ m := by omega
    change successful hb two k n ↔ _
    rw [threshold hb two _ _ hk]
    by_cases cop : Nat.gcd b m=1 <;> simp [minimum,hb,hm,hk,small,cop,answer,two]

theorem exactMinimum (b m k L : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    minimum b m k = some L ↔
      attainable hb hm k L ∧ ∀ n, attainable hb hm k n → L ≤ n := by
  simp only [allLengths b m k _ hb hm hk]
  constructor
  · intro h
    exact ⟨⟨L,h,Nat.le_refl _⟩,by
      rintro n ⟨p,e,a⟩;rw [h] at e;cases e;exact a⟩
  · rintro ⟨⟨p,e,q⟩,u⟩
    have eq := Nat.le_antisymm q (u p ⟨p,e,Nat.le_refl _⟩)
    rwa [←eq]

theorem finiteIff (b m k : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∃ L, minimum b m k = some L) ↔ Nat.gcd b m=1 := by
  by_cases small : m<b
  · by_cases cop : Nat.gcd b m=1 <;> simp [minimum,hb,hm,hk,small,cop]
  · have two : 2 ≤ m := by omega
    by_cases cop : Nat.gcd b m=1 <;> simp [minimum,hb,hm,hk,small,cop,answer,two]

/-- Single decision for the question "is the lower bound insufficient?".
    The Mersenne branch is arithmetic and avoids running the path search. -/
def insufficient (b m k : Nat) : Bool :=
  if hb : 2 ≤ b then
    if Nat.gcd b m ≠ 1 then true else
    if m<b then false else
    if b=2 ∧ k=1 ∧ 2 ≤ depth b m+1 ∧ m+1=2^(depth b m+1) then true else
    if hm : 2 ≤ m then !(fits hb hm k (depth b m) 0) else false
  else false

theorem insufficient_iff (b m k : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    insufficient b m k = true ↔ ¬attainable hb hm k (base b m k) := by
  by_cases small : m<b
  · unfold attainable
    rw [classification b m k _ hb hm small hk]
    by_cases cop : Nat.gcd b m=1 <;> simp [insufficient,hb,small,cop,base]
  have two : 2 ≤ m := by omega
  change _ ↔ ¬successful hb two k (base b m k)
  by_cases cop : Nat.gcd b m=1
  · simp only [insufficient,dif_pos hb,if_neg (show ¬Nat.gcd b m ≠ 1 from fun h => h cop),if_neg small,dif_pos two]
    split
    · rename_i eq
      obtain ⟨rfl,rfl,hd,p⟩ := eq
      refine ⟨?_,fun _ => rfl⟩
      rintro _ ⟨w,l,h⟩
      have z := LoopRivals.strictMersenne two hd p w h
      unfold base at l
      omega
    · rw [Bool.not_eq_true',←Bool.not_eq_true,fits_iff hb two k _ _ hk (depth_spec hb two).1,
        Nat.add_zero]
  · simp [insufficient,hb,cop,threshold hb two _ _ hk]

theorem missingByPaths (b m k : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) :
    insufficient b m k=true ↔
    ∀ w, balanced hb hm k w →
      w.take (2*k+depth b m) = Force.forced hb hm (initial hm) (2*k+depth b m) →
      ∃ D, splitPath (machine hb hm) D (initial hm) w ∧
        cost hb (machine hb hm) D (initial hm) w ≤ 2*k := by
  rw [insufficient_iff b m k hb (by omega) hk]
  change ¬successful hb hm k (base b m k) ↔ _
  rw [shortage hb hm k (depth b m) hk (depth_spec hb hm).1]
  simp only [Force.take_iff hb hm cop,obstruction]

#print axioms missingByPaths
#print axioms allLengths
#print axioms exactMinimum
#print axioms insufficient_iff
#print axioms finiteIff
end Multiply.ExactTest
