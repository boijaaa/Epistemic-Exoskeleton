import Cuts
namespace Multiply
variable {b m : Nat}
def rowOut (N : Machine b m) (a : Row b m) := N.step a.1 a.2
def defect (M N : Machine b m) (a : Row b m) := rowOut N a ≠ rowOut M a

theorem many (M N : Machine b m) (s t : Fin m) (w : List (Fin b))
    (out : N.out = M.out) (sep : ∀ x i j, M.out i x = M.out j x → i = j)
    (a d : Row b m) (diff : a ≠ d) (ha : defect M N a) (hd : defect M N d) :
    (trace M s w).count a + (trace M s w).count d ≤
      2*distance (run N t w) (run M s w)+1 := by
  let f : MapS b m := fun _ j => j
  have good : fit M N f := by
    intro x i j; rw [out]; exact ⟨sep x j i,fun h => congrArg (fun v => M.out v x) h⟩
  have upper := doubleBound M N f good s t w
  suffices z : (trace M s w).count a + (trace M s w).count d ≤
      cost (charge N f) (trace M s w)+1 by omega
  clear upper
  induction w generalizing s with
  | nil => simp [trace,cost]
  | cons x xs ih =>
    have h := ih (M.step s x)
    rw [trace,List.count_cons,List.count_cons]
    simp only [beq_iff_eq]
    cases xs with
    | nil =>
      simp only [trace,cost,List.count_nil]
      split <;> split <;> first | omega | simp_all
    | cons y ys =>
      rw [trace] at h ⊢
      rw [cost]
      simp only [charge,delta,f]
      unfold f at h
      have q (p : Row b m) (e : (s,x) = p) (u : defect M N p) :
          N.step s x ≠ M.step s x := by subst p;exact u
      split <;> rename_i ua <;> split <;> rename_i ud
      · exact absurd (ua.symm.trans ud) diff
      · rw [if_neg (q _ ua ha)];omega
      · rw [if_neg (q _ ud hd)];omega
      · omega

theorem eqM {M N : Machine b m} (h : M.out = N.out) (g : M.step = N.step) : M = N := by
  cases M; cases N; simp_all
def patch (M : Machine b m) (a : Row b m) (q : Fin m) : Machine b m :=
  ⟨M.out,fun i x => if (i,x)=a then q else M.step i x⟩
def OneTest (M : Machine b m) (s : Fin m) (w : List (Fin b)) (k : Nat) :=
  ∀ (a : Row b m) (q t : Fin m), q ≠ rowOut M a ∨ t ≠ s →
    2*k < distance (run (patch M a q) t w) (run M s w)
theorem normalized (M N : Machine b m) (s t : Fin m) (w : List (Fin b)) (k : Nat)
    (out : N.out = M.out) (sep : ∀ x i j, M.out i x = M.out j x → i = j)
    (freq : ∀ a, 2*k+1 ≤ (trace M s w).count a)
    (test : OneTest M s w k) (p : Fin b)
    (near : distance (run N t w) (run M s w) ≤ 2*k) : ∀ u, run N t u = run M s u := by
  have same : ∀ a, ¬ defect M N a := by
    intro a ha
    have e : N.step = (patch M a (rowOut N a)).step := by
      funext i x
      simp only [patch]
      split
      · rename_i h; subst a; rfl
      · rename_i h
        apply Classical.byContradiction; intro no
        have z := many M N s t w out sep (i,x) a h no ha
        have b1 := freq (i,x)
        have b2 := freq a
        omega
    have eq : N = patch M a (rowOut N a) := by
      exact eqM out e
    have z := test a (rowOut N a) t (.inl ha)
    rw [← eq] at z; omega
  have ns : N.step = M.step := by
    funext i x
    exact Classical.byContradiction (same (i,x))
  have eq : N = M := by cases N; cases M; simp_all
  subst N
  by_cases g : t = s
  · subst t; intro u; rfl
  have e : patch M (s,p) (M.step s p) = M := by
    have l : (patch M (s,p) (M.step s p)).step = M.step := by
      funext i x
      simp only [patch]
      split
      · rename_i h; cases h; rfl
      · rfl
    exact eqM rfl l
  have z := test (s,p) (M.step s p) t (.inr g)
  rw [e] at z
  omega
theorem upper (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (w : List (Fin b))
    (k : Nat) (s : Fin m) (p : Fin b)
    (freq : ∀ a, 2*k+1 ≤ (trace (machine hb hm) s w).count a)
    (cuts : CutTest p (trace (machine hb hm) s w) k)
    (one : OneTest (machine hb hm) s w k) :
    robust (machine hb hm) s w k := by
  let M := machine hb hm
  intro y hy z N d
  have near : distance (run N s w) (run M s w) ≤ 2*k := by
    have q := triangle (run N s w) (run M s w) y (by simp [len,hy]) (by simp [len,hy])
    unfold M at *; omega
  obtain ⟨f,inj,good⟩ := align hb hm lt N w s s k freq near
  have un := uniform M N f good inj s s w p k cuts near
  let g : Fin m → Fin m := fun v => Classical.choose (full _ (inj p) v)
  have inv (v) : f p (g v) = v := Classical.choose_spec (full _ (inj p) v)
  let B : Machine b m := ⟨M.out,fun i x => g (N.step (f p i) x)⟩
  have eq (u : List (Fin b)) (i : Fin m) : run B i u = run N (f p i) u := by
    induction u generalizing i with
    | nil => rfl
    | cons x xs ih =>
      have o : N.out (f p i) x = M.out i x := (good x i _).mpr (by rw [un x])
      rw [run.eq_2 B,run.eq_2 N,ih]
      simp only [B,o,inv]
  have e (u) : run B (g s) u = run N s u := by rw [eq,inv]
  intro u
  rw [← e]
  exact normalized M B s (g s) w k rfl (separate hb hm lt) freq one p (by rw [e]; exact near) u

theorem exact_of_cert (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (w : List (Fin b))
    (k : Nat) (p : Fin b)
    (size : w.length = (2*k+1)*b*m)
    (freq : ∀ a, 2*k+1 ≤ (trace (machine hb hm) ⟨0,by omega⟩ w).count a)
    (cuts : CutTest p (trace (machine hb hm) ⟨0,by omega⟩ w) k)
    (one : OneTest (machine hb hm) ⟨0,by omega⟩ w k) :
    robust (machine hb hm) ⟨0,by omega⟩ w k ∧
    ∀ v, robust (machine hb hm) ⟨0,by omega⟩ v k → w.length ≤ v.length := by
  exact ⟨upper hb hm lt w k _ p freq cuts one,fun v h => size ▸ lower hb hm lt v k h⟩
#print axioms exact_of_cert
