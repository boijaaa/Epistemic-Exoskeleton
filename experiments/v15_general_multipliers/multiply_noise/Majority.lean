import WideLower
namespace Multiply.ExactTest
variable {b m : Nat}
abbrev Step (b m : Nat) := Fin m → Fin b → Fin m
abbrev Label (b m : Nat) := Fin m → Fin b → Fin b

/-- Mistakes from predicting y at row (i,j) of the rival transition graph. -/
def penalty (M : Machine b m) (D : Step b m) (i : Fin m) (j y : Fin b) :
    Fin m → Fin m → List (Fin b) → Nat
  | _, _, [] => 0
  | s, t, x::xs =>
    penalty M D i j y (M.step s x) (D t x) xs +
      if i=t ∧ j=x then (if y=M.out s x then 0 else 1) else 0

def least {α : Type} (p : α → Nat) (default : α) : List α → α
  | [] => default
  | a::l => let v := least p default l; if p a ≤ p v then a else v

theorem least_le {α : Type} (p : α → Nat) (z : α) (l : List α)
    (a : α) (h : a ∈ l) : p (least p z l) ≤ p a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [least]
    rcases List.mem_cons.mp h with rfl|e
    · split <;> omega
    · have := ih e; split <;> omega

def digits : (n : Nat) → List (Fin n)
  | 0 => []
  | n+1 => 0::(digits n).map Fin.succ

theorem digit_mem {n : Nat} (i : Fin n) : i ∈ digits n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [digits]
    refine Fin.cases (by simp) (fun j => ?_) i
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j,ih _,rfl⟩))

def mode (hb : 2 ≤ b) (M : Machine b m) (D : Step b m) (z : Fin m)
    (w : List (Fin b)) : Label b m := fun i j =>
  least (fun y => penalty M D i j y z z w) ⟨0,by omega⟩ (digits b)

theorem monoTotal (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (h _) (ih _ _ (fun i => h i.succ))

theorem splitGap (M : Machine b m) (D : Step b m) (a : Label b m)
    (s t : Fin m) (w : List (Fin b)) :
    total m (fun i => total b (fun j => penalty M D i j (a i j) s t w)) =
      gap M ⟨a,D⟩ s t w := by
  induction w generalizing s t with
  | nil =>
    have zero : ∀ n, total n (fun _ => 0)=0 := by
      intro n; induction n <;> simp_all [total]
    simp [gap,run,distance,zero,penalty]
  | cons x w ih =>
    have e : gap M ⟨a,D⟩ s t (x::w) = gap M ⟨a,D⟩ (M.step s x) (D t x) w +
        if a t x=M.out s x then 0 else 1 := rfl
    rw [e,←ih]
    apply bump _ _ _ t
    intro i
    by_cases y : i=t
    · subst i
      rw [if_pos rfl]
      apply bump _ _ _ x
      intro j
      by_cases v : j=x
      · subst j; simp [penalty]
      · simp [penalty,v]
    · simp [penalty,y]

def cost (hb : 2 ≤ b) (M : Machine b m) (D : Step b m) (z : Fin m)
    (w : List (Fin b)) : Nat :=
  gap M ⟨mode hb M D z w,D⟩ z z w

theorem cost_le (hb : 2 ≤ b) (M : Machine b m) (D : Step b m) (z : Fin m)
    (w : List (Fin b)) (a : Label b m) : cost hb M D z w ≤ gap M ⟨a,D⟩ z z w := by
  unfold cost
  rw [←splitGap,←splitGap]
  apply monoTotal
  intro i
  apply monoTotal
  intro j
  exact least_le (fun y => penalty M D i j y z z w) _ _ _ (digit_mem _)

theorem ball (M : Machine b m) (z : Fin m) (w : List (Fin b)) (k : Nat) :
    robust M z w k ↔ ∀ N, gap M N z z w ≤ 2*k → alike M N z z := by
  constructor
  · intro h N e
    obtain ⟨y,l,u,v⟩ := mid (run N z w) (run M z w) k (by rw [len,len]) e
    exact h y (l.trans (len N w z)) v N u
  · intro h y l a N d
    apply h
    have q := triangle (run N z w) (run M z w) y (by rw [len,l]) (by rw [len,l])
    unfold gap
    omega
#print axioms cost_le
#print axioms ball
end Multiply.ExactTest
