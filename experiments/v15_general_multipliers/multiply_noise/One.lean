import Optimal

namespace Multiply
namespace UnitMultiplier
variable {b : Nat}
def identityTable (b : Nat) : Machine b 1 := ⟨fun _ x => x,fun _ _ => 0⟩

theorem oneState (s : Fin 1) : s = 0 := by omega

theorem outDistance (N : Machine b 1) (w : List (Fin b)) :
    distance (run (identityTable b) 0 w) (run N 0 w) =
      w.countP (fun x => decide (x ≠ N.out 0 x)) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have c := oneState (N.step 0 x)
    rw [run,run,distance,c,List.countP_cons]
    simp only [show (identityTable b).step 0 x = 0 from rfl,show (identityTable b).out 0 x=x from rfl,ih,decide_eq_true_eq]
    split <;> first | rfl | (split <;> first | rfl | contradiction)

theorem sufficient (w : List (Fin b)) (k : Nat) (freq : ∀ x, 2*k+1 ≤ w.count x) :
    robust (identityTable b) 0 w k := by
  intro y l a N d
  have small := triangle (run (identityTable b) 0 w) (run N 0 w) y (by rw [len,l]) (by rw [len,l])
  rw [outDistance] at small
  have out (x : Fin b) : N.out 0 x = x := by
    apply Classical.byContradiction;intro ne
    have le : w.count x ≤ w.countP (fun t => decide (t ≠ N.out 0 t)) := by
      suffices ∀ t : List (Fin b), t.count x ≤ t.countP (fun i => decide (i ≠ N.out 0 i)) from this w
      intro t
      induction t with
      | nil => exact Nat.le_refl _
      | cons i t ih =>
        rw [List.countP_cons,List.count_cons]
        by_cases e : i=x
        · subst i;simpa [Ne.symm ne] using ih
        · simp only [beq_iff_eq,if_neg e];split <;> omega
    have := freq x;omega
  intro u
  induction u with
  | nil => rfl
  | cons i u ih => rw [run,run,oneState (N.step 0 i),ih,out];rfl

theorem necessary (hb : 2 ≤ b) (w : List (Fin b)) (k : Nat)
    (h : robust (identityTable b) 0 w k) : (2*k+1)*b ≤ w.length := by
  let M := identityTable b
  have freq (x : Fin b) : 2*k+1 ≤ (trace M 0 w).count (0,x) := by
    let z : Fin b := ⟨0,by omega⟩
    let o : Fin b := ⟨1,by omega⟩
    let y := if x=z then o else z
    have ne : y≠x := by unfold y;split <;> simp_all [z,o] <;> omega
    let N : Machine b 1 := ⟨fun _ i => if i=x then y else i,fun _ _ => 0⟩
    have eq (t : List (Fin b)) : distance (run M 0 t) (run N 0 t) = (trace M 0 t).count (0,x) := by
      induction t with
      | nil => rfl
      | cons i t ih =>
        rw [run,run,distance,trace,List.count_cons]
        by_cases e : i=x
        · subst i;simpa [M,N,identityTable,Ne.symm ne] using ih
        · simpa [M,N,identityTable,e] using ih
    apply Nat.le_of_not_lt;intro bad
    obtain ⟨v,l,a,d⟩ := mid (run M 0 w) (run N 0 w) k (by rw [len,len]) (by rw [eq];omega)
    have q := h v (l.trans (len M _ _)) a N d [x]
    simp [run,N,identityTable,ne] at q
  have lb := sum_lb _ _ _ freq
  have e := mass M w 0
  simp only [total,Nat.add_zero] at e
  rw [Nat.mul_comm,← e];exact lb

theorem unitExact (hb : 2 ≤ b) (k : Nat) :
    (∃ w : List (Fin b), w.length=(2*k+1)*b ∧ robust (identityTable b) 0 w k) ∧
    (∀ w, robust (identityTable b) 0 w k → (2*k+1)*b ≤ w.length) := by
  obtain ⟨l,_,sz,all⟩ := digitList b
  have ex (n : Nat) : ∃ w : List (Fin b), w.length=n*b ∧ ∀ x, n ≤ w.count x := by
    induction n with
    | zero => exact ⟨[],by simp,by simp⟩
    | succ n ih =>
      obtain ⟨w,s,g⟩ := ih
      refine ⟨w++l,by rw [List.length_append,s,sz,Nat.succ_mul],?_⟩
      intro x
      rw [List.count_append]
      exact Nat.add_le_add (g x) (List.count_pos_iff.mpr (all x))
  obtain ⟨w,s,f⟩ := ex (2*k+1)
  exact ⟨⟨w,s,sufficient w k f⟩, fun v => necessary hb v k⟩

end UnitMultiplier

/-- Extension of machine to positive one-digit multipliers, including one. -/
def positiveMachine {b m : Nat} (hb : 2 ≤ b) (_hm : 1 ≤ m) : Machine b m where
  out c x := ⟨(m*x.val+c.val)%b,Nat.mod_lt _ (by omega)⟩
  step c x := ⟨(m*x.val+c.val)/b,by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
    have h := Nat.mul_le_mul_left m x.isLt
    rw [Nat.mul_succ] at h
    omega⟩

theorem positiveExact (b m k : Nat) (hb : 2 ≤ b) (hm : 1 ≤ m) (lt : m < b)
    (cop : Nat.gcd b m=1) (hk : 1 ≤ k) :
    (∃ w : List (Fin b), w.length=(2*k+1)*b*m ∧
      robust (positiveMachine hb hm) ⟨0,by omega⟩ w k) ∧
    (∀ w, robust (positiveMachine hb hm) ⟨0,by omega⟩ w k → (2*k+1)*b*m ≤ w.length) := by
  by_cases h : 2 ≤ m
  · exact exactCoprime b m k hb h lt cop hk
  have u : m=1 := by omega
  subst m
  have id : positiveMachine hb hm = UnitMultiplier.identityTable b := by
    apply eqM
    · funext c x
      have t := UnitMultiplier.oneState c
      subst c
      apply Fin.ext
      change (1*x.val+0)%b=x.val
      rw [Nat.one_mul,Nat.add_zero,Nat.mod_eq_of_lt x.isLt]
    · funext c x
      exact UnitMultiplier.oneState _
  rw [id,Nat.mul_one]
  exact UnitMultiplier.unitExact hb k
#print axioms UnitMultiplier.unitExact
#print axioms positiveExact
end Multiply
