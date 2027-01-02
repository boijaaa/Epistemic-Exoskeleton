import WideReach
namespace Multiply
variable {b m : Nat}

private theorem endAgreement (M N : Machine b m) (step : N.step = M.step)
    (s : Fin m) (t : List (Fin b)) (x : Fin b)
    (u : run N s (t++[x]) = run M s (t++[x])) :
    N.out (endAt M s t) x = M.out (endAt M s t) x := by
  induction t generalizing s with
  | nil => exact (List.cons.inj u).1
  | cons y t ih =>
    rw [List.cons_append,run,run,step] at u
    exact ih _ (List.cons.inj u).2

private theorem tightSum (n a : Nat) (f : Fin n → Nat) (h : ∀ i, a ≤ f i)
    (eq : total n f=n*a) (i : Fin n) : f i=a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [total,Nat.succ_mul] at eq
    have lo := h 0
    have rest := sum_lb n a (fun j => f j.succ) (fun j => h _)
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · exact ih (fun t => f t.succ) (fun t => h _) (by omega) j


/-- Each input-state pair must be visited at least 2k+1 times, even when
    reaching its state from zero takes several digits. -/
theorem wideFreq (hb : 2 ≤ b) (hm : 2 ≤ m) (w : List (Fin b)) (k : Nat)
    (h : robust (machine hb hm) ⟨0,by omega⟩ w k) (c : Fin m) (x : Fin b) :
    2*k+1 ≤ (trace (machine hb hm) ⟨0,by omega⟩ w).count (c,x) := by
  let M := machine hb hm
  let a : Fin m := ⟨0,by omega⟩
  change 2*k+1 ≤ (trace M a w).count (c,x)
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
  obtain ⟨t,q⟩ := wideReach hb hm a c
  have bad := h y (by simpa [len] using L) u N v (t++[x])
  have e := endAgreement M N rfl a t x bad
  change endAt M a t = c at q
  rw [q] at e
  exact ne (by simpa [N] using e)

theorem wideLower (hb : 2 ≤ b) (hm : 2 ≤ m) (w : List (Fin b)) (k : Nat)
    (h : robust (machine hb hm) ⟨0,by omega⟩ w k) :
    (2*k+1)*b*m ≤ w.length := by
  let M := machine hb hm
  let a : Fin m := ⟨0,by omega⟩
  have bound := sum_lb m (b*(2*k+1)) (fun c => total b (fun x => (trace M a w).count (c,x)))
    (fun c => sum_lb _ _ _ (wideFreq hb hm w k h c))
  rw [mass] at bound
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using bound

/-- Equality in the length bound forces exact uniformity across all rows. -/
theorem wideTight (hb : 2 ≤ b) (hm : 2 ≤ m) (w : List (Fin b)) (k : Nat)
    (h : robust (machine hb hm) ⟨0,by omega⟩ w k)
    (e : w.length = (2*k+1)*b*m) (c : Fin m) (x : Fin b) :
    (trace (machine hb hm) ⟨0,by omega⟩ w).count (c,x)=2*k+1 := by
  let M := machine hb hm
  let a : Fin m := ⟨0,by omega⟩
  let f := fun (d : Fin m) (y : Fin b) => (trace M a w).count (d,y)
  have g := wideFreq hb hm w k h
  have row := tightSum m (b*(2*k+1)) (fun d => total b (f d))
    (fun d => sum_lb _ _ _ (g d)) (by
      unfold f
      rw [mass,e]
      simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]) c
  exact tightSum b (2*k+1) (f c) (g c) row x
#print axioms wideFreq
#print axioms wideLower
#print axioms wideTight
end Multiply
