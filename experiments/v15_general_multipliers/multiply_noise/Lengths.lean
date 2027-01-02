import Optimal
namespace Multiply
variable {b m k : Nat}

/-- Appending higher digits cannot destroy identification, even when
    substitutions may be placed anywhere in the longer answer. -/
theorem robustAppend {M : Machine b m} {s : Fin m} {w : List (Fin b)}
    (h : robust M s w k) (t : List (Fin b)) : robust M s (w++t) k := by
  intro y l e N d
  have near : gap M N s s (w++t) ≤ 2*k := by
    have q := triangle (run N s (w++t)) (run M s (w++t)) y (by rw [len,l]) (by rw [len,l])
    unfold gap;omega
  rw [gap_append] at near
  obtain ⟨v,lv,nv,mv⟩ := mid (run N s w) (run M s w) k (by rw [len,len])
    (Nat.le_trans (Nat.le_add_right _ _) near)
  exact h v (lv.trans (len N w s)) mv N nv

/-- Complete set of feasible lengths. -/
theorem feasibleLength (b m k n : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (hk : 1 ≤ k) :
    (∃ w : List (Fin b), w.length = n ∧ robust (machine hb hm) ⟨0,by omega⟩ w k) ↔
      Nat.gcd b m = 1 ∧ (2*k+1)*b*m ≤ n := by
  rw [← withinBudget b m k n hb hm lt hk]
  constructor
  · rintro ⟨w,l,r⟩;exact ⟨w,Nat.le_of_eq l,r⟩
  · rintro ⟨w,l,r⟩
    let t := List.replicate (n-w.length) (⟨0,by omega⟩ : Fin b)
    exact ⟨w++t,by simp only [t,List.length_append,List.length_replicate];omega,robustAppend r t⟩
#print axioms robustAppend
#print axioms feasibleLength
end Multiply
