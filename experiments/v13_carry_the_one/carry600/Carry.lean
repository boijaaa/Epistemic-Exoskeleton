import Std
namespace Carry
abbrev Pair (b : Nat) := Fin b × Fin b
abbrev Row (b : Nat) := Bool × Pair b
structure Machine (b : Nat) where
  out : Row b → Fin b
  step : Row b → Bool
variable {b : Nat}
def add (h : 2 ≤ b) : Machine b where
  out := fun (c,x,y) => ⟨(x.val+y.val+c.toNat)%b,Nat.mod_lt _ (by omega)⟩
  step := fun (c,x,y) => decide (b ≤ x.val+y.val+c.toNat)
def trace (m : Machine b) (c : Bool) : List (Pair b) → List (Row b)
| [] => []
| x::xs => (c,x)::trace m (m.step (c,x)) xs
def run (m : Machine b) (w : List (Pair b)) := (trace m false w).map m.out
def dist {α : Type} [DecidableEq α] : List α → List α → Nat
| [], y => y.length
| x, [] => x.length
| a::x, b::y => dist x y + if a = b then 0 else 1
def robust (m : Machine b) (w : List (Pair b)) (k : Nat) :=
  ∀ y, y.length = w.length → dist (run m w) y ≤ k →
    ∀ m', dist (run m' w) y ≤ k → m' = m
theorem mid {α : Type} [DecidableEq α] (x y : List α) (k : Nat)
    (hl : x.length = y.length) (h : dist x y ≤ 2*k) :
    ∃ z, z.length = x.length ∧ dist x z ≤ k ∧ dist y z ≤ k := by
  suffices ∀ a d : Nat, dist x y ≤ a+d →
      ∃ z, z.length = x.length ∧ dist x z ≤ a ∧ dist y z ≤ d by
    exact this k k (by omega)
  clear h
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all [dist]
  | cons i x ih =>
    cases y with
    | nil => simp at hl
    | cons j y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      intro a d e
      simp only [dist] at e
      by_cases q : i = j
      · subst j
        obtain ⟨z,l,u,v⟩ := ih y hl a d (by simp_all)
        exact ⟨i::z,by simp [l],by simp [dist,u],by simp [dist,v]⟩
      · simp [q] at e
        by_cases p : a = 0
        · obtain ⟨z,l,u,v⟩ := ih y hl a (d-1) (by omega)
          exact ⟨i::z,by simp [l],by simp [dist,u],by simp [dist,Ne.symm q]; omega⟩
        · obtain ⟨z,l,u,v⟩ := ih y hl (a-1) d (by omega)
          exact ⟨j::z,by simp [l],by simp [dist,q]; omega,by simp [dist,v]⟩

def total : (n : Nat) → (Fin n → Nat) → Nat
| 0, _ => 0
| n+1, f => f 0 + total n (fun i => f i.succ)
theorem sum_lb (n a : Nat) (f : Fin n → Nat) (h : ∀ i, a ≤ f i) :
    n*a ≤ total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.succ_mul,Nat.add_comm (n*a)]
    exact Nat.add_le_add (h _) (ih _ (fun i => h i.succ))
theorem bump (n : Nat) (f g : Fin n → Nat) (j : Fin n) (d : Nat)
    (h : ∀ i, g i = f i + if i = j then d else 0) :
    total n g = total n f + d := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [total,total,h]
    revert h
    refine Fin.cases ?_ (fun t => ?_) j
    · intro hh
      have eq : (fun i : Fin n => g i.succ) = fun i => f i.succ := by
        funext i
        simp [hh,Fin.succ_ne_zero]
      rw [eq]
      simp
      omega
    · intro hh
      have eq := ih (fun i => f i.succ) (fun i => g i.succ) t
        (by intro i; simp [hh])
      rw [eq]
      simp [Nat.add_assoc,Ne.symm (Fin.succ_ne_zero t)]

def hits (l : List (Row b)) (x y : Fin b) :=
  l.count (false,x,y) + l.count (true,x,y)
theorem mass (l : List (Row b)) :
    total b (fun x => total b (hits l x)) = l.length := by
  induction l with
  | nil =>
    have zero : ∀ n, total n (fun _ => 0) = 0 := by
      intro n
      induction n <;> simp_all [total]
    unfold hits; simp [zero]
  | cons r l ih =>
    obtain ⟨c,x,y⟩ := r
    rw [List.length_cons,← ih]
    apply bump _ _ _ x
    intro i
    apply bump _ _ _ y
    intro j
    cases c <;> by_cases u : i = x <;> by_cases v : j = y <;>
      simp [hits,List.count_cons,u,v,show (x = i) = (i = x) from propext eq_comm, show (y = j) = (j = y) from propext eq_comm] <;> omega

theorem size (m : Machine b) (w : List (Pair b)) (c : Bool) :
    (trace m c w).length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons x w ih => simp [trace,ih]

theorem lower (hb : 2 ≤ b) (m : Machine b) (w : List (Pair b)) (k : Nat)
    (h : robust m w k) : 2*b*b*(2*k+1) ≤ w.length := by
  let l := trace m false w
  have freq (r : Row b) : 2*k+1 ≤ l.count r := by
    let a : Fin b := ⟨0,by omega⟩
    let d : Fin b := ⟨1,by omega⟩
    let t := if m.out r = a then d else a
    have ne : t ≠ m.out r := by
      have ad : d ≠ a := by simp [a,d]
      unfold t
      split
      · rename_i q; rw [q]; exact ad
      · rename_i q; exact Ne.symm q
    let f := fun i => if i = r then t else m.out i
    let M : Machine b := ⟨f,m.step⟩
    have eq (p : List (Pair b)) (c : Bool) : trace M c p = trace m c p := by
      induction p generalizing c with
      | nil => rfl
      | cons x p ih => exact congrArg (List.cons (c,x)) (ih _)
    have dif (s : List (Row b)) : dist (s.map m.out) (s.map f) = s.count r := by
      induction s with
      | nil => simp [dist]
      | cons i s ih =>
        by_cases u : i = r
        · subst i; simp [dist,f,Ne.symm ne,List.count_cons,ih]
        · simp [dist,f,u,List.count_cons,ih]
    apply Nat.le_of_not_lt; intro small
    obtain ⟨z,len,u,v⟩ := mid (l.map m.out) (l.map f) k (by simp)
      (by rw [dif]; omega)
    have bad := h z (by simpa [l,size] using len) u M (by unfold run; rw [eq]; exact v)
    have e := congrArg (fun N : Machine b => N.out r) bad
    exact ne (by simpa [M,f] using e)
  have bound := sum_lb b (b*((2*k+1)+(2*k+1))) (fun x => total b (hits l x))
    (fun x => sum_lb b _ _ (fun y => Nat.add_le_add (freq (false,x,y)) (freq (true,x,y))))
  rw [mass,show l.length = w.length from size m w false] at bound
  rw [← Nat.two_mul] at bound
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using bound

theorem decimal_lower (w : List (Pair 10)) (h : robust (add (by decide : 2 ≤ 10)) w 1) :
    600 ≤ w.length := lower (by decide) _ _ _ h
#print axioms lower
#print axioms decimal_lower
end Carry
