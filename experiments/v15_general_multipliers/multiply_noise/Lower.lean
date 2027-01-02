import Impossible
namespace Multiply
variable {b m : Nat}
theorem mid (x y : List (Fin b)) (k : Nat)
    (hl : x.length = y.length) (h : distance x y ≤ 2*k) :
    ∃ z, z.length = x.length ∧ distance x z ≤ k ∧ distance y z ≤ k := by
  suffices ∀ a d : Nat, distance x y ≤ a+d →
      ∃ z, z.length = x.length ∧ distance x z ≤ a ∧ distance y z ≤ d by
    exact this k k (by omega)
  clear h
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all [distance]
  | cons i x ih =>
    cases y with
    | nil => simp at hl
    | cons j y =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      intro a d e
      simp only [distance] at e
      by_cases q : i = j
      · subst j
        obtain ⟨z,l,u,v⟩ := ih y hl a d (by simp_all)
        exact ⟨i::z,by simp [l],by simp [distance,u],by simp [distance,v]⟩
      · simp [q] at e
        by_cases p : a = 0
        · obtain ⟨z,l,u,v⟩ := ih y hl a (d-1) (by omega)
          exact ⟨i::z,by simp [l],by simp [distance,u],by simp [distance,Ne.symm q]; omega⟩
        · obtain ⟨z,l,u,v⟩ := ih y hl (a-1) d (by omega)
          exact ⟨j::z,by simp [l],by simp [distance,q]; omega,by simp [distance,v]⟩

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

theorem triangle (x y z : List (Fin b))
    (a : x.length = z.length) (b : y.length = z.length) :
    distance x y ≤ distance x z + distance y z := by
  induction x generalizing y z with
  | nil => cases z <;> cases y <;> simp_all [distance]
  | cons i x ih =>
    cases z with
    | nil => simp at a
    | cons l z =>
      cases y with
      | nil => simp at b
      | cons j y =>
        simp at a b
        have := ih y z a b
        simp only [distance]
        split <;> split <;> split <;> first | omega | simp_all

def trace (M : Machine b m) (s : Fin m) : List (Fin b) → List (Fin m × Fin b)
| [] => []
| x::xs => (s,x)::trace M (M.step s x) xs
theorem len (M : Machine b m) (w : List (Fin b)) (s : Fin m) :
    (run M s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih => simp [run,ih]
theorem mass (M : Machine b m) (w : List (Fin b)) (s : Fin m) :
    total m (fun c => total b (fun x => (trace M s w).count (c,x))) = w.length := by
  induction w generalizing s with
  | nil =>
    have zero : ∀ n, total n (fun _ => 0) = 0 := by
      intro n; induction n <;> simp_all [total]
    simp [trace,zero]
  | cons y w ih =>
    rw [List.length_cons,← ih (M.step s y)]
    apply bump _ _ _ s
    intro i
    apply bump _ _ _ y
    intro j
    by_cases u : i = s <;> by_cases v : j = y <;>
      simp [trace,List.count_cons,u,v,show (s=i) = (i=s) from propext eq_comm,show (y=j) = (j=y) from propext eq_comm]
theorem reach (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (c : Fin m) :
    ∃ x, (machine hb hm).step ⟨0,by omega⟩ x = c := by
  let x := (c.val*b+(m-1))/m
  have h := Nat.div_add_mod (c.val*b+(m-1)) m
  have t := Nat.mod_lt (c.val*b+(m-1)) (show 0 < m by omega)
  have lo : c.val*b ≤ m*x := by unfold x; omega
  have hi : m*x < (c.val+1)*b := by rw [Nat.succ_mul]; unfold x; omega
  have xb : x < b := by
    have l := Nat.mul_le_mul_right b c.isLt
    apply Nat.lt_of_not_ge
    intro p
    have q := Nat.mul_le_mul_left m p
    change m*b ≤ m*x at q
    change (c.val+1)*b ≤ m*b at l
    omega
  refine ⟨⟨x,xb⟩,Fin.ext ?_⟩
  simpa [machine] using Nat.div_eq_of_lt_le lo hi

theorem lower (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (w : List (Fin b)) (k : Nat)
    (h : robust (machine hb hm) ⟨0,by omega⟩ w k) :
    (2*k+1)*b*m ≤ w.length := by
  let M := machine hb hm
  let a : Fin m := ⟨0,by omega⟩
  have freq (c : Fin m) (x : Fin b) : 2*k+1 ≤ (trace M a w).count (c,x) := by
    let z : Fin b := ⟨0,by omega⟩
    let o : Fin b := ⟨1,by omega⟩
    let d := if M.out c x = z then o else z
    have ne : d ≠ M.out c x := by
      unfold d; split
      · rename_i q; rw [q]; simp [z,o]
      · rename_i q; exact Ne.symm q
    let N : Machine b m := ⟨fun i j => if (i,j) = (c,x) then d else M.out i j, M.step⟩
    have dif (l : List (Fin b)) (s : Fin m) :
        distance (run M s l) (run N s l) = (trace M s l).count (c,x) := by
      induction l generalizing s with
      | nil => rfl
      | cons j l ih =>
        simp only [run,trace,distance,List.count_cons,beq_iff_eq]
        change distance (run M _ l) (run N (M.step s j) l) + _ = _
        rw [ih]
        by_cases u : (s,j) = (c,x)
        · cases u; simp [N,Ne.symm ne]
        · simp only [N,if_neg u,Nat.add_zero,if_true]
    apply Nat.le_of_not_lt; intro small
    obtain ⟨y,L,u,v⟩ := mid (run M a w) (run N a w) k (by simp [len]) (by rw [dif];omega)
    obtain ⟨t,q⟩ := reach hb hm lt c
    have bad := h y (by simpa [len] using L) u N v [t,x]
    change run N a [t,x] = run M a [t,x] at bad
    change M.step a t = c at q
    simp [run,N,q] at bad
    exact ne bad.2
  have bound := sum_lb m (b*(2*k+1)) (fun c => total b (fun x => (trace M a w).count (c,x)))
    (fun c => sum_lb _ _ _ (freq c))
  rw [mass] at bound
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using bound
#print axioms lower
