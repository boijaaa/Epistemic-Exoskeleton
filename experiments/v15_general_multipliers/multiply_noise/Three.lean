import Finite
namespace Multiply
theorem extM {N B : M} (h : ∀ c x, N.out c x = B.out c x ∧ N.step c x = B.step c x) : N = B := by
  have e : N.out = B.out := funext fun c => funext fun x => (h c x).1
  have f : N.step = B.step := funext fun c => funext fun x => (h c x).2
  cases N; cases B; simp_all
def code (N : M) (c : Fin 2) (x : Fin 3) : Fin 6 := ⟨(N.out c x).val+3*(N.step c x).val,by omega⟩
theorem classify (N : M) (h : N ≠ T) : valid N = true := by
  let f := code N
  have e : make (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2) = N := by
    apply extM
    intro c x
    have eq : tab (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2) c x = f c x := by
      have a : c=0 ∨ c=1 := by omega
      have b : x=0 ∨ x=1 ∨ x=2 := by omega
      rcases a with rfl|rfl <;> rcases b with rfl|rfl|rfl <;> rfl
    simp only [make,eq]; simp only [f,code,Fin.ext_iff]; constructor <;> omega
  have q := finite (f 0 0) (f 0 1) (f 0 2) (f 1 0) (f 1 1) (f 1 2)
  rw [e] at q
  exact q.resolve_left fun r => h (extM r)
theorem joinLoss (N : M) (c : Fin 2) (a b : W) (h : lastS T 0 a = 0) :
    loss N c (a++b) = loss N c a + loss N (lastS N c a) b := by
  suffices ∀ d, distance (run N c (a++b)) (run T d (a++b)) =
      distance (run N c a) (run T d a) + distance (run N (lastS N c a) b) (run T (lastS T d a) b) by
    simpa only [loss,h] using this 0
  clear h
  induction a generalizing c with
  | nil => intro d; simp [run,distance,lastS]
  | cons x xs ih =>
    intro d
    simp only [List.cons_append,run,distance,lastS,ih]
    have q := ih (N.step c x) (T.step d x)
    simp only [HAppend.hAppend,Append.append] at q ⊢
    omega
theorem Padd (N : M) (n : Nat) (w : W) (h : lastS N (u N) P = u N) :
    loss N (u N) (rep P n ++ w) = n*loss N (u N) P + loss N (u N) w := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,List.append_assoc,joinLoss _ _ P _ (by decide),h,ih,Nat.succ_mul]
    omega
theorem byTwo {motive : Nat → Prop} (zero : motive 0) (one : motive 1) (more : ∀ n, motive n → motive (n+2)) (n : Nat) : motive n := by
  suffices motive n ∧ motive (n+1) from this.1
  induction n with
  | zero => exact ⟨zero,one⟩
  | succ i ih => exact ⟨ih.2,more i ih.1⟩
theorem sep (N : M) (h : N ≠ T) (n : Nat) :
    2*(n+1)+1 ≤ loss N 0 (exampleW (n+1)) := by
  have f := classify N h
  simp only [valid,decide_eq_true_eq] at f
  obtain ⟨hu,hv,b1,b2,b3,inc⟩ := f
  unfold exampleW
  rw [Nat.add_sub_cancel,rep,List.append_assoc,joinLoss _ _ P _ (by decide)]
  change _ ≤ loss N 0 P + loss N (u N) _
  rw [Padd _ _ _ hu]
  cases n with
  | zero => simpa [rep] using b1
  | succ n =>
    rw [rep,List.append_assoc,joinLoss _ _ A _ (by decide)]
    change _ ≤ _ + (_ + (_ + loss N (v N) _))
    induction n using byTwo with
    | zero => simp [rep]; omega
    | one =>
      simp only [rep,List.append_nil]
      rw [joinLoss _ _ A _ (by decide)]
      change _ ≤ _ + (_ + (_ + (_ + loss N (t N) Z)))
      omega
    | more n ih =>
      rw [rep,rep,List.append_assoc,List.append_assoc,joinLoss _ _ A _ (by decide)]
      change _ ≤ _ + (_ + (_ + (_ + loss N (t N) _)))
      rw [joinLoss _ _ A _ (by decide),hv,show n+2+1=n+1+2 by omega,Nat.add_mul]
      omega
theorem repLen (w : W) (n : Nat) : (rep w n).length = n*w.length := by
  induction n <;> simp_all [rep,Nat.succ_mul,Nat.add_comm]
theorem exact32 (k : Nat) (hk : 1 ≤ k) :
    (∃ w : W, w.length = (2*k+1)*3*2 ∧ robust T 0 w k) ∧
    (∀ w : W, robust T 0 w k → (2*k+1)*3*2 ≤ w.length) := by
  refine ⟨⟨exampleW k,?_,?_⟩, fun w h => lower (by decide) (by decide) (by decide) w k h⟩
  · simp only [exampleW,List.length_append,repLen]
    change k*2 + ((k-1)*10+16) = _
    omega
  · intro y l a N b w
    by_cases he : N = T
    · rw [he]
    have r := triangle (run N 0 (exampleW k)) (run T 0 (exampleW k)) y
      (by simp [len,l]) (by simp [len,l])
    have q := sep N he (k-1)
    rw [Nat.sub_add_cancel hk] at q
    unfold loss at q
    omega
#print axioms exact32
