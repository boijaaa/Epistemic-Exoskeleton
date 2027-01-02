import Lower
namespace Multiply
variable {b m : Nat}
abbrev Row (b m : Nat) := Fin m × Fin b
def delta {α : Type} [DecidableEq α] (x y : α) : Nat := if x = y then 0 else 1
theorem full {n : Nat} (f : Fin n → Fin n)
    (inj : ∀ i j, f i = f j → i = j) (v : Fin n) : ∃ i, f i = v := by
  induction n with
  | zero => exact Fin.elim0 v
  | succ n ih =>
    let g (i : Fin (n+1)) := if i = f 0 then (0 : Fin (n+1)) else if i = 0 then f 0 else i
    have inv (i) : g (g i) = i := by
      by_cases h : i = f 0
      · subst i; by_cases q : f 0 = 0 <;> simp [g,q]
      · by_cases q : i = 0 <;> simp_all [g]
    have gi (i j) (eq : g i = g j) : i = j := by rw [← inv i,eq,inv]
    have z : g (f 0) = 0 := by simp [g]
    have nz (i : Fin n) : g (f i.succ) ≠ 0 := by
      intro h
      exact Fin.succ_ne_zero i (inj _ _ (gi _ _ (h.trans z.symm)))
    let d (i : Fin n) := (g (f i.succ)).pred (nz i)
    have ds (i : Fin n) : (d i).succ = g (f i.succ) := Fin.succ_pred _ _
    have di (i j) (h : d i = d j) : i = j := by
      have a := congrArg Fin.succ h
      rw [ds,ds] at a
      exact Fin.succ_inj.mp (inj _ _ (gi _ _ a))
    by_cases e : g v = 0
    · exact ⟨0,gi _ _ (z.trans e.symm)⟩
    obtain ⟨i,t⟩ := ih d di ((g v).pred e)
    exact ⟨i.succ,gi _ _ (by rw [← ds,t,Fin.succ_pred])⟩

theorem separate (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (x : Fin b) (i j : Fin m)
    (h : (machine hb hm).out i x = (machine hb hm).out j x) : i = j := by
  have e := congrArg Fin.val h
  change (m*x.val+i.val)%b = (m*x.val+j.val)%b at e
  rw [← Nat.mod_add_mod,← Nat.mod_add_mod (m*x.val) b j.val] at e
  have t := Nat.mod_lt (m*x.val) (show 0 < b by omega)
  have sub (a : Nat) (ha : a < 2*b) :
      a % b = if a < b then a else a-b := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [sub _ (by omega),sub (_+j.val) (by omega)] at e
  split at e <;> split at e <;> omega

theorem missing (M N : Machine b m) (i : Fin m) (d : Fin b)
    (h : ∀ j, N.out j d ≠ M.out i d) (s t : Fin m) (w : List (Fin b)) :
    (trace M s w).count (i,d) ≤ distance (run N t w) (run M s w) := by
  induction w generalizing s t with
  | nil => simp [trace,run,distance]
  | cons x xs ih =>
    have q := ih (M.step s x) (N.step t x)
    rw [trace,List.count_cons,run,run,distance]
    by_cases a : (s,x) = (i,d)
    · cases a; simp [h,q]
    · rw [if_neg (by simpa only [beq_iff_eq] using a)]; omega
abbrev MapS (b m : Nat) := Fin b → Fin m → Fin m
def bij (f : MapS b m) := ∀ x i j, f x i = f x j → i = j
def fit (M N : Machine b m) (f : MapS b m) :=
  ∀ x s t, N.out t x = M.out s x ↔ t = f x s
theorem align (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (N : Machine b m)
    (w : List (Fin b)) (s t : Fin m) (k : Nat)
    (freq : ∀ a, 2*k+1 ≤ (trace (machine hb hm) s w).count a)
    (h : distance (run N t w) (run (machine hb hm) s w) ≤ 2*k) :
    ∃ f, bij f ∧ fit (machine hb hm) N f := by
  let M := machine hb hm
  have all (x : Fin b) (i : Fin m) : ∃ j, N.out j x = M.out i x := by
    apply Classical.byContradiction
    intro no
    have a := missing M N i x (fun j p => no ⟨j,p⟩) s t w
    have z := freq (i,x)
    unfold M at a; omega
  let f : MapS b m := fun x i => Classical.choose (all x i)
  have fe (x i) : N.out (f x i) x = M.out i x := Classical.choose_spec (all x i)
  have fi : bij f := by
    intro x i j u
    exact separate hb hm lt x i j (by change M.out i x = M.out j x; rw [← fe,← fe x j,u])
  refine ⟨f,fi,?_⟩
  intro x i j
  obtain ⟨l,rfl⟩ := full _ (fi x) j
  constructor
  · intro q
    have e := separate hb hm lt x l i ((fe x l).symm.trans q)
    rw [e]
  · intro e; rw [e]; exact fe x i

def cost {α : Type} (price : α → α → Nat) : List α → Nat
| [] => 0
| [_] => 0
| a::d::xs => price a d + cost price (d::xs)
def charge (N : Machine b m) (f : MapS b m) (a d : Row b m) :=
  delta (N.step (f a.2 a.1) a.2) (f d.2 d.1)
def first (f : MapS b m) (s t : Fin m) : List (Fin b) → Nat
| [] => 0
| x::_ => delta t (f x s)

theorem doubleBound (M N : Machine b m) (f : MapS b m) (good : fit M N f)
    (s t : Fin m) (w : List (Fin b)) :
    cost (charge N f) (trace M s w) + first f s t w ≤
    2 * distance (run N t w) (run M s w) := by
  induction w generalizing s t with
  | nil => simp [cost,trace,distance,run,first]
  | cons x xs ih =>
    have h := ih (M.step s x) (N.step t x)
    cases xs with
    | nil =>
      simp [first,delta,trace,cost,run,distance,good x s t]
      split <;> omega
    | cons y ys =>
      simp only [trace,first,delta] at h
      rw [trace,trace,cost,first,run.eq_2 N t x,run.eq_2 M s x,distance]
      simp only [charge,delta,good x s t]
      by_cases u : t = f x s
      · subst t; simp only [if_true]; omega
      · simp only [if_neg u]; split <;> omega
#print axioms align
#print axioms doubleBound
