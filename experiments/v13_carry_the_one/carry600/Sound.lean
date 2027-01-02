import Base
open Std.Sat
namespace Carry
theorem decode (r : R) : dec (rid r) = r ∧ rid r < 200 := by
  obtain ⟨c,x,y⟩ := r
  cases c <;> simp [dec,rid,Fin.ext_iff] <;> omega
def val (m : M) (s : Nat → Bool) (e : Nat → Nat) (j : Nat) :=
  let i := j/5
  match j%5 with
  | 0 => s i
  | 1 => decide (1 ≤ e i)
  | 2 => decide (2 ≤ e i)
  | 3 => m.step (dec i)
  | _ => decide ((m.out (dec (i/10))).val = i%10)
variable (m : M) (s : Nat → Bool) (e : Nat → Nat)
@[simp] theorem vs (i : Nat) : val m s e (st i) = s i := by
  simp [val,st]
@[simp] theorem vo (i : Nat) : val m s e (one i) = decide (1 ≤ e i) := by
  unfold one val
  rw [show (i*5+1)/5 = i by omega,show (i*5+1)%5 = 1 by omega]
@[simp] theorem vt (i : Nat) : val m s e (two i) = decide (2 ≤ e i) := by
  unfold two val
  rw [show (i*5+2)/5 = i by omega,show (i*5+2)%5 = 2 by omega]
@[simp] theorem vr (r : R) : val m s e (tr r) = m.step r := by
  unfold tr val
  rw [show (rid r*5+3)/5 = rid r by omega,show (rid r*5+3)%5 = 3 by omega]
  simp [(decode r).1]
@[simp] theorem vd (r : R) (d : D) : val m s e (out r d) = decide (m.out r = d) := by
  unfold out val
  generalize ht : rid r*10+d.val = t
  rw [show (t*5+4)/5 = t by omega,show (t*5+4)%5 = 4 by omega]
  simp [show t/10 = rid r by omega,show t%10 = d.val by omega,(decode r).1,Fin.ext_iff]
theorem first (h : m ≠ A) : CNF.Clause.eval (val m s e) (rows.bind diff) = true := by
  apply Decidable.byContradiction
  intro q
  simp at q
  have each (r : R) : m.step r = A.step r ∧ m.out r = A.out r := by
    have mem : r ∈ rows := List.mem_map.mpr ⟨rid r,List.mem_range.mpr (decode r).2,(decode r).1⟩
    have l : ∀ a ∈ diff r, val m s e a.1 ≠ a.2 := by
      intro a ha u
      have mm : a ∈ rows.bind diff := List.mem_bind.mpr ⟨r,mem,ha⟩
      have pass : CNF.Clause.eval (val m s e) (rows.bind diff) = true :=
        List.any_eq_true.mpr ⟨a,mm,by simp [u]⟩
      simp [q] at pass
    have p := l _ (List.mem_cons_self _ _)
    have t := l (out r (A.out r),false) (by simp [diff])
    simp [diff] at p t
    exact ⟨by cases z : A.step r <;> simp_all,t⟩
  apply h
  have o : m.out = A.out := funext fun r => (each r).2
  have t : m.step = A.step := funext fun r => (each r).1
  cases m
  simp only at o t
  rw [o,t]

theorem exclusive : CNF.eval (val m s e) (rows.map excl) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  have ne : A.out (false,r.2) ≠ A.out (true,r.2) := by
    simp [A,add,Fin.ext_iff]; omega
  simp [excl]
  by_cases q : m.out r = A.out (false,r.2)
  · exact Or.inr fun t => ne (q.symm.trans t)
  · exact Or.inl q

theorem good (i : Nat) (r : R) (d : D)
    (t : s (i+1) = m.step (s i,r.2))
    (u : e (i+1) = e i + if m.out (s i,r.2) = d then 0 else 1)
    (v : e (i+1) ≤ 2) : CNF.eval (val m s e) (block i r d) = true := by
  obtain ⟨c,x⟩ := r
  by_cases h : s i = c
  · subst c
    simp only at t u
    by_cases q : m.out (s i,x) = d <;> simp [block,t,q] <;>
      simp [q] at u <;> omega
  · cases c <;> simp at h <;> simp [block,h]

def input (w : W) (i : Nat) := (w.drop i).head?.getD (0,0)
def state (m : M) (w : W) : Nat → Bool
| 0 => false
| i+1 => m.step (state m w i,input w i)
def answer (m : M) (w : W) (i : Nat) := m.out (state m w i,input w i)
def cost (m : M) (w : W) : Nat → Nat
| 0 => 0
| i+1 => cost m w i + if answer m w i = answer A w i then 0 else 1
def tailOut (m : M) (w : W) (i : Nat) (l : W) := (trace m (state m w i) l).map m.out

theorem chain_ok (w : W) (l : W) (i : Nat) (h : w.drop i = l)
    (budget : cost m w i + dist (tailOut m w i l) (tailOut A w i l) ≤ 2) :
    CNF.eval (val m (state m w) (cost m w)) (chain i (state A w i) l) = true := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have hx : input w i = x := by
      unfold input
      rw [h]; rfl
    have ht : w.drop (i+1) = xs := by
      rw [Nat.add_comm,← List.drop_drop,h]; rfl
    have next (N : M) : state N w (i+1) = N.step (state N w i,x) := by rw [state,hx]
    have cc : cost m w (i+1) = cost m w i +
        if m.out (state m w i,x) = A.out (state A w i,x) then 0 else 1 := by
      rw [cost]; simp [answer,hx]
    simp only [tailOut,trace,List.map_cons,dist,← next] at budget
    have lim : cost m w (i+1) ≤ 2 := by omega
    have rest := ih (i+1) ht (by unfold tailOut; omega)
    rw [next] at rest
    rw [chain,CNF.eval_append,CNF.eval_append,rest,
      good m _ _ i (false,x) _ (next m) cc lim,
      good m _ _ i (true,x) _ (next m) cc lim]
    rfl

theorem separates (w : W) (unsat : (formula w).Unsat)
    (h : dist (run m w) (run A w) ≤ 2) : m = A := by
  apply Classical.byContradiction
  intro ne
  have ch := chain_ok m w w 0 rfl (by rw [cost,Nat.zero_add]; exact h)
  have bad := unsat (val m (state m w) (cost m w))
  unfold formula at bad
  change CNF.eval _ ( _ ++ _ ++ chain 0 (state A w 0) w) = false at bad
  rw [CNF.eval_append,ch,CNF.eval_append,exclusive,CNF.eval_cons,CNF.eval_cons,first _ _ _ ne] at bad
  simp [state] at bad

theorem triangle {α : Type} [DecidableEq α] (x y z : List α)
    (a : x.length = z.length) (b : y.length = z.length) :
    dist x y ≤ dist x z + dist y z := by
  induction x generalizing y z with
  | nil => cases z <;> cases y <;> simp_all [dist]
  | cons i x ih =>
    cases z with
    | nil => simp at a
    | cons l z =>
      cases y with
      | nil => simp at b
      | cons j y =>
        simp at a b
        have := ih y z a b
        simp only [dist]
        split <;> split <;> split <;> first | omega | simp_all

theorem sufficient (w : W) (u : (formula w).Unsat) : robust A w 1 := by
  intro z hz p N q
  apply separates N w u
  have t := triangle (run N w) (run A w) z (by simp [run,size,hz]) (by simp [run,size,hz])
  omega
