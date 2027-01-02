import Split
import Forced
namespace Multiply.ExactTest
variable {b m : Nat}

/-- Stream over a finite function space, stopping at the first witness. -/
def existsFn {α : Type} (choices : (α → Bool) → Bool) :
    (n : Nat) → ((Fin n → α) → Bool) → Bool
  | 0, p => p (fun i => Fin.elim0 i)
  | n+1, p => choices (fun a => existsFn choices n (fun f => p (fun i => Fin.cases a f i)))

theorem existsFn_iff {α : Type} (choices : (α → Bool) → Bool)
    (h : ∀ q, choices q = true ↔ ∃ a, q a=true) (n : Nat) (p : (Fin n → α) → Bool) :
    existsFn choices n p = true ↔ ∃ f, p f=true := by
  induction n with
  | zero =>
    rw [existsFn]
    constructor
    · exact fun t => ⟨_,t⟩
    · rintro ⟨f,t⟩
      have e : f = fun i => Fin.elim0 i := by funext i;exact Fin.elim0 i
      rwa [←e]
  | succ n ih =>
    rw [existsFn,h]
    constructor
    · rintro ⟨x,q⟩
      obtain ⟨f,u⟩ := (ih _).mp q
      exact ⟨_,u⟩
    · rintro ⟨f,q⟩
      refine ⟨f 0,(ih _).mpr ⟨fun i => f i.succ,?_⟩⟩
      have e : (fun i => Fin.cases (f 0) (fun j => f j.succ) i) = f := by
        funext i; refine Fin.cases rfl (fun j => ?_) i; simp
      rwa [e]

def anyDigit (m : Nat) (p : Fin m → Bool) := (digits m).any p
theorem anyDigit_iff (m : Nat) (p : Fin m → Bool) :
    anyDigit m p=true ↔ ∃ x, p x=true := by
  simp [anyDigit,List.any_eq_true,digit_mem]

def anyStep (b m : Nat) (p : Step b m → Bool) := existsFn (existsFn (anyDigit m) b) m p
theorem anyStep_iff (b m : Nat) (p : Step b m → Bool) :
    anyStep b m p=true ↔ ∃ D, p D=true :=
  existsFn_iff _ (existsFn_iff _ (anyDigit_iff m) b) m p

def detects (M : Machine b m) (D : Step b m) (z : Fin m) (w : List (Fin b)) :=
  let ps := pairs M D z z w
  ps.any fun p => ps.any fun q => decide (p.1=q.1 ∧ p.2≠q.2)

theorem detects_iff (M : Machine b m) (D : Step b m) (z : Fin m) (w : List (Fin b)) :
    detects M D z w=true ↔ splitPath M D z w := by
  simp only [detects,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨c,u⟩,e,⟨d,v⟩,a,h,n⟩
    change c=d at h
    subst d
    exact ⟨c,u,v,e,a,n⟩
  · rintro ⟨c,u,v,e,a,n⟩
    exact ⟨(c,u),e,(c,v),a,rfl,n⟩

def blocked (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b)) :=
  anyStep b m (fun D => detects (machine hb hm) D (initial hm) w &&
    decide (cost hb (machine hb hm) D (initial hm) w ≤ 2*k))

theorem blocked_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b)) :
    blocked hb hm k w = true ↔ obstruction hb hm k w := by
  simp only [blocked,anyStep_iff,Bool.and_eq_true,detects_iff,decide_eq_true_eq,obstruction]

abbrev Quota (b m : Nat) := Fin m × Fin b → Nat
def capacity (q : Quota b m) := total m fun c => total b fun x => q (c,x)
def spend (q : Quota b m) (a : Fin m × Fin b) : Quota b m :=
  fun p => if p=a then q p-1 else q p

theorem debit (q : Quota b m) (s : Fin m) (x : Fin b) :
    capacity q = capacity (spend q (s,x)) + (if q (s,x)=0 then 0 else 1) := by
  apply bump _ _ _ s
  intro i
  by_cases e : i=s
  · subst i
    rw [if_pos rfl]
    apply bump _ _ _ x
    intro y
    by_cases g : y=x
    · subst y;simp [spend];split <;> omega
    · simp [spend,g]
  · simp [spend,e]

theorem fixedCap (r : Nat) : capacity (b:=b) (m:=m) (fun _ => r) = r*b*m := by
  have cn (n v : Nat) : total n (fun _ => v) = v*n := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,Nat.mul_succ,Nat.add_comm]
  simp only [capacity,cn]

def covers (M : Machine b m) (s : Fin m) (q : Quota b m) (w : List (Fin b)) :=
  ∀ p, q p ≤ (trace M s w).count p

theorem coversNext (M : Machine b m) (s : Fin m) (q : Quota b m) (x : Fin b)
    (w : List (Fin b)) : covers M s q (x::w) ↔ covers M (M.step s x) (spend q (s,x)) w := by
  unfold covers
  apply forall_congr'
  intro p
  rw [trace]
  by_cases h : p=(s,x)
  · subst p;rw [List.count_cons_self];simp [spend]; omega
  · rw [List.count_cons_of_ne h];simp [spend,h]

/-- Search paths without materializing the list of words. The first P output
    digits must be maximal. e counts the visits available beyond the quotas. -/
def walk (M : Machine b m) : Nat → Fin m → Quota b m → Nat → Nat →
    (List (Fin b) → Bool) → Bool
  | 0, _, q, _, P, test => decide (P=0) && decide (∀ c x, q (c,x)=0) && test []
  | n+1, s, q, e, P, test =>
    anyDigit b fun x =>
      decide (P=0 ∨ (M.out s x).val=b-1) &&
      decide (q (s,x)≠0 ∨ e≠0) &&
      walk M n (M.step s x) (spend q (s,x)) (if q (s,x)=0 then e-1 else e)
        (P-1) (fun w => test (x::w))

theorem capacity_le (M : Machine b m) (s : Fin m) (q : Quota b m) (w : List (Fin b))
    (h : covers M s q w) : capacity q ≤ w.length := by
  rw [←mass M w s]
  exact monoTotal _ _ _ (fun i => monoTotal _ _ _ (fun j => h (i,j)))

open Force in
theorem walk_iff (M : Machine b m) (n : Nat) (s : Fin m) (q : Quota b m) (e P : Nat)
    (test : List (Fin b) → Bool) (budget : n=capacity q+e) :
    walk M n s q e P test = true ↔ ∃ w, w.length=n ∧ maximal M s w P ∧ covers M s q w ∧ test w=true := by
  induction n generalizing s q e P test with
  | zero =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq,List.length_eq_zero]
    constructor
    · rintro ⟨⟨rfl,h⟩,a⟩
      refine ⟨[],rfl,trivial,?_,a⟩
      rintro ⟨c,x⟩
      exact Nat.le_of_eq (h c x)
    · rintro ⟨_,rfl,h,q,t⟩
      have p : P=0 := by cases P <;> simp_all [maximal]
      exact ⟨⟨p,fun c x => Nat.eq_zero_of_le_zero (q (c,x))⟩,t⟩
  | succ n ih =>
    have step (x : Fin b) (ok : q (s,x) ≠ 0 ∨ e ≠ 0) :
        n=capacity (spend q (s,x)) + (if q (s,x)=0 then e-1 else e) := by
      have := debit q s x
      split <;> split at this <;> omega
    have mx (x : Fin b) (w : List (Fin b)) :
        maximal M s (x::w) P ↔ (P=0 ∨ (M.out s x).val=b-1) ∧ maximal M (M.step s x) w (P-1) := by
      cases P <;> simp [maximal]
    simp only [walk,anyDigit_iff,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨x,⟨a,ok⟩,t⟩
      obtain ⟨w,l,h,v,d⟩ := (ih _ _ _ _ _ (step x ok)).mp t
      exact ⟨x::w,by simp [l],(mx x w).mpr ⟨a,h⟩,(coversNext _ _ _ _ _).mpr v,d⟩
    · rintro ⟨w,l,h,v,t⟩
      cases w with
      | nil => simp at l
      | cons x w =>
        obtain ⟨a,g⟩ := (mx x w).mp h
        have v' := (coversNext _ _ _ _ _).mp v
        have ok : q (s,x) ≠ 0 ∨ e ≠ 0 := by
          have r := capacity_le _ _ _ _ v'
          have := debit q s x
          rw [List.length_cons] at l
          split at this <;> omega
        exact ⟨x,⟨a,ok⟩,(ih _ _ _ _ _ (step x ok)).mpr ⟨w,by simpa using l,g,v',t⟩⟩

def base (b m k : Nat) := (2*k+1)*b*m

/-- The executable decision at excess e. D satisfies b^D < m.
    In applications use the largest such D to prune as soon as possible. -/
def fits (hb : 2 ≤ b) (hm : 2 ≤ m) (k D e : Nat) : Bool :=
  walk (machine hb hm) (base b m k+e) (initial hm) (fun _ => 2*k+1) e (2*k+D)
    (fun w => !(blocked hb hm k w))

def successful (hb : 2 ≤ b) (hm : 2 ≤ m) (k n : Nat) :=
  ∃ w, w.length=n ∧ robust (machine hb hm) (initial hm) w k

theorem fits_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (k D e : Nat) (hk : 1 ≤ k) (lo : b^D<m) :
    fits hb hm k D e = true ↔ successful hb hm k (base b m k+e) := by
  unfold fits
  rw [walk_iff _ _ _ _ _ _ _ (by rw [fixedCap];rfl)]
  simp only [Bool.not_eq_true',Bool.not_eq_false',←Bool.not_eq_true,blocked_iff]
  constructor
  · rintro ⟨w,l,_,v,g⟩
    exact ⟨w,l,(criterion hb hm k w).mpr ⟨fun c x => v (c,x),g⟩⟩
  · rintro ⟨w,l,g⟩
    obtain ⟨v,no⟩ := (criterion hb hm k w).mp g
    exact ⟨w,l,Force.required hb hm k D hk lo w g,fun ⟨c,x⟩ => v c x,no⟩

def balanced (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b)) :=
  ∀ c x, (trace (machine hb hm) (initial hm) w).count (c,x)=2*k+1

theorem balanceLength (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b))
    (h : balanced hb hm k w) : w.length=base b m k := by
  rw [←mass (machine hb hm) w (initial hm)]
  unfold balanced at h
  simp only [h]
  exact fixedCap (b:=b) (m:=m) _

/-- A necessary and sufficient condition for the counting bound to fail.
    Only quota-balanced paths with the forced initial output need be considered. -/
theorem shortage (hb : 2 ≤ b) (hm : 2 ≤ m) (k D : Nat) (hk : 1 ≤ k) (lo : b^D<m) :
    ¬successful hb hm k (base b m k) ↔
    ∀ w, balanced hb hm k w →
      Force.maximal (machine hb hm) (initial hm) w (2*k+D) → obstruction hb hm k w := by
  constructor
  · intro no w bal _
    apply Classical.byContradiction
    intro safe
    exact no ⟨w,balanceLength hb hm k w bal,(criterion hb hm k w).mpr
      ⟨fun c x => Nat.le_of_eq (bal c x).symm,safe⟩⟩
  · rintro all ⟨w,l,h⟩
    exact ((criterion hb hm k w).mp h).2
      (all w (wideTight hb hm w k h l) (Force.required hb hm k D hk lo w h))
#print axioms shortage
#print axioms fits_iff
end Multiply.ExactTest
