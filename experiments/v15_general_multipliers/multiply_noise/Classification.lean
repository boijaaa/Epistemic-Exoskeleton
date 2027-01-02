import Lengths
import One
namespace Multiply

/-- Exactly the possible one-example lengths for every positive one-digit multiplier.
    The equality w.length = n is intentional. -/
theorem classification (b m k n : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) (lt : m < b)
    (hk : 1 ≤ k) :
    (∃ w : List (Fin b), w.length = n ∧
       robust (positiveMachine hb hm) ⟨0,by omega⟩ w k) ↔
    Nat.gcd b m = 1 ∧ (2*k+1)*b*m ≤ n := by
  constructor
  · rintro ⟨w,e,h⟩
    have cop : Nat.gcd b m=1 := by
      by_cases two : 2 ≤ m
      · exact (iff_coprime hb two lt k hk).mp ⟨w,h⟩
      · rw [show m=1 by omega];simp
    exact ⟨cop,Nat.le_trans ((positiveExact b m k hb hm lt cop hk).2 w h) (Nat.le_of_eq e)⟩
  · rintro ⟨cop,u⟩
    obtain ⟨w,l,h⟩ := (positiveExact b m k hb hm lt cop hk).1
    let t := List.replicate (n-w.length) (⟨0,by omega⟩ : Fin b)
    exact ⟨w++t,by simp only [t,List.length_append,List.length_replicate];omega,robustAppend h t⟩

#print axioms classification
end Multiply
