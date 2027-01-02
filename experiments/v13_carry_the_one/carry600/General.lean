import Sound
namespace Carry
variable {b : Nat}
theorem criterion (m : Machine b) (w : List (Pair b)) (k : Nat) :
    robust m w k ↔ ∀ N, dist (run N w) (run m w) ≤ 2*k → N = m := by
  constructor
  · intro h N d
    obtain ⟨z,l,u,v⟩ := mid (run N w) (run m w) k (by simp [run,size]) d
    exact h z (by simpa [run,size] using l) v N u
  · intro h z l u N v
    apply h
    have := triangle (run N w) (run m w) z (by simp [run,size,l]) (by simp [run,size,l])
    omega

theorem absent (m N : Machine b) (r : Row b)
    (h : ∀ s, N.out (s,r.2) ≠ m.out r)
    (w : List (Pair b)) (a c : Bool) :
    (trace m a w).count r ≤ dist ((trace N c w).map N.out) ((trace m a w).map m.out) := by
  induction w generalizing a c with
  | nil => simp [trace,dist]
  | cons x xs ih =>
    have t := ih (m.step (a,x)) (N.step (c,x))
    simp only [trace,List.map_cons,List.count_cons,dist,beq_iff_eq]
    by_cases q : (a,x) = r
    · subst r
      have f : N.out (c,x) ≠ m.out (a,x) := h c
      simp [f,t]
    · simp [q]; omega

def flip (c z : Bool) := if z then !c else c
theorem distinct (hb : 2 ≤ b) (x : Pair b) : (add hb).out (false,x) ≠ (add hb).out (true,x) := by
    simp [add,Fin.ext_iff]
    generalize x.1.val + x.2.val = n
    rw [Nat.add_mod (a := n) (b := 1)]
    rw [Nat.mod_eq_of_lt (show 1 < b by omega)]
    by_cases h : n%b+1 < b
    · rw [Nat.mod_eq_of_lt h]; omega
    · have t := Nat.mod_lt n (show 0 < b by omega)
      rw [show n%b+1=b by omega,Nat.mod_self]; omega
theorem orient (hb : 2 ≤ b) (N : Machine b) (w : List (Pair b)) (k : Nat)
    (freq : ∀ r, 2*k+1 ≤ (trace (add hb) false w).count r)
    (near : dist (run N w) (run (add hb) w) ≤ 2*k) :
    ∃ z : Pair b → Bool, ∀ x c, N.out (flip c (z x),x) = (add hb).out (c,x) := by
  have each (r : Row b) : ∃ s, N.out (s,r.2) = (add hb).out r := by
    apply Classical.byContradiction
    intro h
    have bad := absent (add hb) N r (fun s q => h ⟨s,q⟩) w false false
    have := freq r
    unfold run at near
    omega
  refine ⟨fun x => decide (N.out (false,x) ≠ (add hb).out (false,x)),?_⟩
  intro x
  have ne := distinct hb x
  obtain ⟨s,p⟩ := each (false,x)
  obtain ⟨t,q⟩ := each (true,x)
  simp only at p q
  have d : s ≠ t := by intro e; subst t; exact ne (p.symm.trans q)
  intro c
  cases s <;> cases t <;> cases c <;> simp_all [flip,Ne.symm ne]
#print axioms criterion
#print axioms orient

-- A proposed interpretation predicts which hidden state produces the true digit.
def predState (z : Pair b → Bool) (r : Row b) := flip r.1 (z r.2)
def broken (N : Machine b) (z : Pair b → Bool) : List (Row b) → Nat
| a::d::xs => (if N.step (predState z a,a.2) = predState z d then 0 else 1) +
              broken N z (d::xs)
| _ => 0

def headCost (z : Pair b → Bool) (a c : Bool) : List (Pair b) → Nat
| [] => 0
| x::_ => if c = flip a (z x) then 0 else 1

theorem edges (m N : Machine b) (z : Pair b → Bool)
    (matchOut : ∀ x c s, N.out (s,x) = m.out (c,x) ↔ s = flip c (z x))
    (w : List (Pair b)) (a c : Bool) :
    broken N z (trace m a w) + headCost z a c w
      ≤ 2 * dist ((trace N c w).map N.out) ((trace m a w).map m.out) := by
  induction w generalizing a c with
  | nil => simp [trace,dist,broken,headCost]
  | cons x xs ih =>
    have h := ih (m.step (a,x)) (N.step (c,x))
    cases xs with
    | nil =>
      simp [trace,dist,broken,headCost,matchOut]
      split <;> omega
    | cons y ys =>
      simp only [trace,headCost,List.map_cons,dist,matchOut] at h
      simp only [trace,List.map_cons,dist,matchOut,headCost]
      rw [broken]
      simp only [predState]
      by_cases p : c = flip a (z x)
      · subst c; simp only [if_true]; omega
      · simp only [if_neg p]; split <;> omega
#print axioms edges

theorem reduce_upper (hb : 2 ≤ b) (w : List (Pair b)) (k : Nat)
    (freq : ∀ r, 2*k+1 ≤ (trace (add hb) false w).count r)
    (cut : ∀ (N : Machine b) z, broken N z (trace (add hb) false w) ≤ 4*k →
      ∃ q, ∀ x, z x = q)
    (constantCase : ∀ (N : Machine b) (q : Bool),
      (∀ x c, N.out (flip c q,x) = (add hb).out (c,x)) →
      dist (run N w) (run (add hb) w) ≤ 2*k → N = add hb) :
    robust (add hb) w k := by
  rw [criterion]
  intro N h
  obtain ⟨z,eq⟩ := orient hb N w k freq h
  have iffOut : ∀ x c s, N.out (s,x) = (add hb).out (c,x) ↔ s = flip c (z x) := by
    intro x c s
    have a := eq x false
    have t := eq x true
    have ne := distinct hb x
    cases c <;> cases s <;> cases hx : z x <;> simp [hx,flip] at a t ⊢ <;>
      simp [a,t,ne,Ne.symm ne]
  have lim := edges _ _ _ iffOut w false false
  unfold run at h
  obtain ⟨q,u⟩ := cut N z (by omega)
  apply constantCase N q _ h
  intro x c
  rw [← u x]; exact eq x c
#print axioms reduce_upper
