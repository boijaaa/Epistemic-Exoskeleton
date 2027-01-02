import Splice
import Layer
namespace Multiply
variable {b m : Nat}
def priced (extra : Bool) (z : Fin m) (p : Fin b) (E : Edges b m) (n t : Nat) :=
  ∀ (j : Fin m) (u : Fin b → Bool) (f : Row b m → Bool), mix u →
    (extra = false ∨ j ≠ z ∨ ¬ Outside p u) →
    (if j=z then n else t) ≤ pay (layer j u f) E
def singles (z : Fin m) (p : Fin b) (L : List (Row b m)) (n : Nat) :=
  ∀ (j : Fin m) (u v : Fin b → Bool) (f g : Row b m → Bool), j ≠ z →
    Outside p u → Outside p v → mix u → mix v →
    n ≤ matching (plus (layer z u f) (layer j v g)) L

def column (E : Edges b m) (j : Fin m) : List (Group b m) :=
  let edges := slice j E
  let rows := (edges.map Prod.fst).eraseDups
  rows.map fun r => (r,(edges.filter fun e => e.1 == r).map fun e => e.2.2)
def priceOK (extra : Bool) (z : Fin m) (p : Fin b) (E : Edges b m) (n t : Nat) : Prop :=
  ∀ j, let g := column E j
       (slice j E).Perm (expand j g) ∧ ∀ u ∈ allBits b, mix u →
         (extra = false ∨ j ≠ z ∨ ¬ Outside p u) → (if j=z then n else t) ≤ score u g
instance (extra : Bool) (z : Fin m) (p : Fin b) (E : Edges b m) (n t : Nat) :
    Decidable (priceOK extra z p E n t) := by unfold priceOK;infer_instance
theorem priceSound {extra : Bool} {z : Fin m} {p : Fin b} {E : Edges b m} {n t : Nat}
    (h : priceOK extra z p E n t) : priced extra z p E n t := by
  intro j u f v a
  rw [← paySlice,payPerm _ _ _ (h j).1]
  exact Nat.le_trans ((h j).2 u (completeBits u) v a) (groupsPay _ _ _ _)

def singOK (z : Fin m) (p : Fin b) (L : List (Row b m)) (n : Nat) :=
  ∀ j, j ≠ z → ∀ g ∈ predictions (makeSel z p L j),
    n ≤ (fast (partialPrice z j p (makeSel z p L j) g) L).1
instance (z : Fin m) (p : Fin b) (L : List (Row b m)) (n : Nat) :
    Decidable (singOK z p L n) := by unfold singOK;infer_instance
theorem singSound (M : Machine b m) {z : Fin m} {p : Fin b} {L : List (Row b m)} {n : Nat}
    (leg : ∀ e ∈ links L, legal M e) (h : singOK z p L n) : singles z p L n := by
  intro j u v f g ne a d hu hv
  let pred (x : Row b m) := if rowOut M x=z then decide (f x=u p) else decide (g x=v p)
  obtain ⟨y,mem,eq⟩ := predComplete pred (makeSel z p L j)
  have bnd := h j ne y mem
  rw [fastEq] at bnd
  refine Nat.le_trans bnd (matchMono _ _ _ ?_)
  intro x t hh
  have hx : rowOut M x=t.1 := leg (x,t) hh
  unfold partialPrice
  split
  · rename_i s
    rw [eq x s.1]
    rcases s.2 with q|q
    · simp [pred,hx,q,plus,layer,Ne.symm ne,contrast p u a hu]
    · simp [pred,hx,q,plus,layer,ne,contrast p v d hv]
  · omega

theorem jointBudget (extra : Bool) (z : Fin m) (p : Fin b) (L : List (Row b m)) (k : Nat)
    (h : priced extra z p (links L) (2*k) (2*k+1))
    (r : extra=true → singles z p L (2*k+1)) : CutTest p L k := by
  intro x y i j u v f g ne a d cond
  have hu : mix u := ⟨x,y,a⟩
  have hv : mix v := ⟨x,y,d⟩
  by_cases rare : extra=true ∧ Outside p u ∧ Outside p v
  · obtain ⟨t,q,s⟩ := rare
    by_cases iz : i=z
    · subst i; right;exact r t j u v f g (Ne.symm ne) q s hu hv
    by_cases jz : j=z
    · subst j;right
      have eq : plus (layer i u f) (layer z v g) = plus (layer z v g) (layer i u f) := by
        funext a b; exact Nat.add_comm _ _
      rw [eq]; exact r t i v u g f iz s q hv hu
    have l := h i u f hu (.inr (.inl iz))
    have o := h j v g hv (.inr (.inl jz))
    rw [if_neg iz,payPath] at l
    rw [if_neg jz,payPath] at o
    left;rw [costPlus];omega
  have e : extra=false ∨ (¬Outside p u ∧ ¬Outside p v) := by
    cases extra with
    | false => exact .inl rfl
    | true =>
      rcases cond with ⟨s,t⟩|p
      · exact .inr ⟨fun l => a (l _ _ s t),fun l => d (l _ _ s t)⟩
      · exact False.elim (rare ⟨rfl,p⟩)
  have l := h i u f hu (e.imp_right fun g => .inr g.1)
  have o := h j v g hv (e.imp_right fun g => .inr g.2)
  rw [payPath] at l o
  left;rw [costPlus]
  split at l <;> split at o <;> first | omega | simp_all
#print axioms jointBudget
