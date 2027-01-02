import Mask
namespace Multiply
variable {b m : Nat}
instance (p : Fin b) (u : Fin b → Bool) : Decidable (Outside p u) := by
  unfold Outside; infer_instance
instance (u : Fin b → Bool) : Decidable (mix u) := by
  apply decidable_of_iff (¬∀ x y, u x = u y)
  constructor
  · intro h; apply Classical.byContradiction;intro q
    exact h fun x y => Classical.byContradiction fun e => q ⟨x,y,e⟩
  · rintro ⟨x,y,h⟩ q; exact h (q x y)
instance (z : Fin m) (p : Fin b) (l : List (Row b m)) (k : Nat)
    (groups : Fin m → List (Group b m)) : Decidable (Bounds z p l k groups) := by
  unfold Bounds; infer_instance
instance (z : Fin m) (p : Fin b) (l : List (Row b m)) (k : Nat)
    (sel : Fin m → List (Row b m)) : Decidable (Rare z p l k sel) := by
  unfold Rare; infer_instance
def makeGroups (l : List (Row b m)) (j : Fin m) : List (Group b m) :=
  let edges := slice j (links l)
  let rows := (edges.map Prod.fst).eraseDups
  rows.map fun r => (r, (edges.filter fun e => e.1 == r).map fun e => e.2.2)
def makeSel (z : Fin m) (p : Fin b) (l : List (Row b m)) (j : Fin m) :=
  ((links l |>.filter fun e => (e.2.1 == z || e.2.1 == j) && e.2.2 == p).map Prod.fst).eraseDups
def Check (M : Machine b m) (z : Fin m) (p : Fin b) (w : List (Fin b)) (k : Nat) :=
  let l := trace M z w
  w.length = (2*k+1)*b*m ∧ (∀ i x, 2*k+1 ≤ l.count (i,x)) ∧
  Bounds z p l k (makeGroups l) ∧ Rare z p l k (makeSel z p l) ∧
  ∀ i x q t, q ≠ M.step i x ∨ t ≠ z →
    2*k < distance (run (patch M (i,x) q) t w) (run M z w)
instance (M : Machine b m) (z : Fin m) (p : Fin b) (w : List (Fin b)) (k : Nat) :
    Decidable (Check M z p w k) := by
  unfold Check; dsimp only;infer_instance
def Exact (b m k : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) :=
    (∃ w : List (Fin b), w.length = (2*k+1)*b*m ∧ robust (machine hb hm) ⟨0,by omega⟩ w k) ∧
    (∀ w, robust (machine hb hm) ⟨0,by omega⟩ w k → (2*k+1)*b*m ≤ w.length)
theorem fromCheck (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (w : List (Fin b))
    (k : Nat) (p : Fin b) (c : Check (machine hb hm) ⟨0,by omega⟩ p w k) : Exact b m k hb hm := by
  obtain ⟨sz,ct,g,r,t⟩ := c
  have test := verifiedCuts _ _ _ _ _ _ _ (legalPath _ _ (tracePath (machine hb hm) _ w)) g r
  exact ⟨⟨w,sz,upper hb hm lt w k _ p (fun ⟨i,x⟩ => ct i x) test (fun ⟨i,x⟩ => t i x)⟩,
    fun v h => lower hb hm lt v k h⟩
#print axioms fromCheck
