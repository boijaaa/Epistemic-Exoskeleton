import Tiles
namespace Multiply
variable {b m : Nat}
def Front (M : Machine b m) : Nat → List (Row b m) → Prop
| 0, _ => True
| _+1, [] => False
| 1, _::_ => True
| n+2, a::l => (∀ i, a.1 < i → M.step a.1 a.2 < M.step i a.2) ∧ Front M (n+1) l

theorem front_distance (M : Machine b m)
    (sep : ∀ x i j, M.out i x = M.out j x → i = j)
    (n : Nat) (w : List (Fin b)) (s t : Fin m) (st : s < t)
    (h : Front M n (trace M s w)) :
    n ≤ distance (run M t w) (run M s w) := by
  induction n generalizing s t w with
  | zero => omega
  | succ n ih =>
    cases w with
    | nil => simp [trace,Front] at h
    | cons x xs =>
      have ne : M.out t x ≠ M.out s x := fun q => by have := sep x t s q; omega
      rw [run.eq_2 _ t x,run.eq_2 _ s x,distance,if_neg ne]
      cases n with
      | zero => omega
      | succ n =>
        rw [trace,Front] at h
        exact Nat.succ_le_succ (ih xs _ _ (h.1 t st) h.2)

theorem threshold (hb : 2 ≤ b) (hm : 2 ≤ m) (x : Fin b) (c : Fin m)
    (eq : (m*x.val+c.val)%b = b-1) (i : Fin m) (hi : c < i) :
    (machine hb hm).step c x < (machine hb hm).step i x := by
  have a := Nat.div_add_mod (m*x.val+c.val) b
  have d := Nat.div_add_mod (m*x.val+i.val) b
  have v := Nat.mod_lt (m*x.val+i.val) (show 0 < b by omega)
  change (m*x.val+c.val)/b < (m*x.val+i.val)/b
  apply Nat.lt_of_not_ge
  intro g
  have := Nat.mul_le_mul_left b g
  omega
def Pack (M : Machine b m) (l : List (Row b m)) (n : Nat) :=
  ∀ a, Tiles M a l n ∨ (n ≤ exits a l ∧ ∀ i, i ≠ a.1 → M.step i a.2 ≠ M.step a.1 a.2)
theorem one_of_pack (M : Machine b m) (s : Fin m) (zero : s.val = 0)
    (w : List (Fin b)) (k : Nat)
    (sep : ∀ x i j, M.out i x = M.out j x → i = j)
    (front : Front M (2*k+1) (trace M s w))
    (pack : Pack M (trace M s w) (2*k+1)) : OneTest M s w k := by
  intro a q t h
  by_cases neq : q ≠ rowOut M a
  · rw [← measure _ _ _ _ _ sep]
    rcases pack a with tile|⟨lb,keep⟩
    · exact charged _ _ _ _ _ neq tile (tracePath _ _ _) _
    · have u := stable _ _ _ neq keep _ (tracePath M s w) t
      omega
  · have e : patch M a q = M := by
      refine eqM rfl ?_
      funext i x
      simp only [patch]
      split
      · rename_i u; subst a;exact Classical.byContradiction neq
      · rfl
    rw [e]
    have g := h.resolve_left neq
    exact front_distance M sep _ w s t (by omega) front
theorem optimal (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (k : Nat)
    (w : List (Fin b)) (p : Fin b)
    (size : w.length = (2*k+1)*b*m)
    (freq : ∀ a, 2*k+1 ≤ (trace (machine hb hm) ⟨0,by omega⟩ w).count a)
    (cuts : CutTest p (trace (machine hb hm) ⟨0,by omega⟩ w) k)
    (front : Front (machine hb hm) (2*k+1) (trace (machine hb hm) ⟨0,by omega⟩ w))
    (pack : Pack (machine hb hm) (trace (machine hb hm) ⟨0,by omega⟩ w) (2*k+1)) :
    robust (machine hb hm) ⟨0,by omega⟩ w k ∧
    ∀ v, robust (machine hb hm) ⟨0,by omega⟩ v k → w.length ≤ v.length :=
  exact_of_cert hb hm lt w k p size freq cuts
    (one_of_pack _ _ rfl w k (separate hb hm lt) front pack)
#print axioms optimal
