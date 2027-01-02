import LoopRivals
namespace Multiply.LoopRivals
variable {m : Nat}

theorem zerosOnly (hm : 2 ≤ m) (w : W) (h : cnt hm (z hm) w 1 = 0) :
    w = List.replicate (cnt hm (z hm) w 0) 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e : x=0 ∨ x=1 := by omega
    rcases e with rfl|rfl
    · simp only [cnt,trace,List.count_cons_of_ne (by simp : (z hm,(1 : Fin 2)) ≠ (z hm,0)),zeroStep] at h
      rw [show cnt hm (z hm) (0::w) 0 = cnt hm (z hm) w 0 + 1 by simp [cnt,trace],List.replicate_succ]
      exact congrArg (List.cons 0) (ih h)
    · simp [cnt,trace] at h

theorem oneGap (hm : 2 ≤ m) (s q : Fin m) (eq : q.val=1) (w : W)
    (h : cnt hm s w 1 = 0) (l : cnt hm s w 0 ≤ 3) :
    distance (run (changeLoop hm q) s w) (run (T hm) s w) ≤ 1 := by
  induction w generalizing s with
  | nil => simp [run,distance]
  | cons x w ih =>
    by_cases e : s=z hm
    · subst s
      obtain ⟨n,u,v⟩ : ∃ n : Nat, x::w = List.replicate n 0 ∧ n ≤ 3 :=
        ⟨_,zerosOnly hm _ h,l⟩
      have a : (changeLoop hm q).step (z hm) 0 = q := by simp [changeLoop]
      have b : (changeLoop hm q).step q 0 = z hm := by
        have ne : q ≠ z hm := by intro r;rw [r] at eq;cases eq
        simp only [changeLoop,ne,false_and,if_false]
        apply Fin.ext
        change (m*0+q.val)/2=0
        simp [eq]
      have o : (changeLoop hm q).out (z hm) 0 = (T hm).out (z hm) 0 := rfl
      rw [u]
      have p : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
      rcases p with rfl|rfl|rfl|rfl <;>
        simp [List.replicate_succ,run,distance,a,b,o] <;> split <;> omega
    · have t := ih ((T hm).step s x)
      have ok (i : Fin 2) : cnt hm s (x::w) i = cnt hm ((T hm).step s x) w i := by
        have v : (z hm,i) ≠ (s,x) := fun a => e (congrArg Prod.fst a).symm
        simp only [cnt,trace,List.count_cons_of_ne v]
      rw [ok] at h l
      rw [run,run,distance]
      simpa [changeLoop,e] using t h l

/-- A possible second use of the modified transition must be in the last
    two zeros, since the modified trajectory stays above the reference one. -/
theorem tailEqual (hm : 2 ≤ m) (s t q : Fin m) (e : s.val ≤ t.val)
    (even : q.val%2=0) (w : W) (h : cnt hm s w 1=0) (l : cnt hm s w 0 ≤ 2) :
    run (changeLoop hm q) t w = run (T hm) t w := by
  induction w generalizing s t with
  | nil => rfl
  | cons x w ih =>
    by_cases u : t=z hm
    · subst t
      have v : s=z hm := Fin.ext (by change s.val ≤ 0 at e;change s.val=0;omega)
      subst s
      obtain ⟨n,a,b⟩ : ∃ n : Nat, x::w = List.replicate n 0 ∧ n ≤ 2 :=
        ⟨_,zerosOnly hm _ h,l⟩
      have c : (changeLoop hm q).step (z hm) 0 = q := by simp [changeLoop]
      have o : (changeLoop hm q).out (z hm) 0 = (T hm).out (z hm) 0 := rfl
      have g : (changeLoop hm q).out q 0 = (T hm).out (z hm) 0 := by
        apply Fin.ext
        change (m*0+q.val)%2=(m*0+0)%2
        simp [even]
      rw [a]
      have p : n=0 ∨ n=1 ∨ n=2 := by omega
      rcases p with rfl|rfl|rfl <;> simp [List.replicate_succ,run,c,g,o]
    · have lt : ((T hm).step s x).val ≤ ((T hm).step t x).val := by
        change (m*x.val+s.val)/2 ≤ (m*x.val+t.val)/2
        omega
      have a : (changeLoop hm q).step t x = (T hm).step t x := by simp [changeLoop,u]
      have d := ih _ _ lt
      rw [run,run,a]
      refine congrArg (List.cons ((T hm).out t x)) (d ?_ ?_) <;>
        simp only [cnt,trace,List.count_cons] at * <;> omega

theorem tailOne (hm : 2 ≤ m) (q : Fin m) (eq : q.val=1) (w : W)
    (h : cnt hm ((T hm).step (z hm) 1) w 1 = 0) (l : cnt hm ((T hm).step (z hm) 1) w 0 ≤ 3) :
    distance (run (changeLoop hm q) (z hm) (1::w)) (run (T hm) (z hm) (1::w)) ≤ 1 := by
  rw [run,run,distance]
  simpa [changeLoop] using oneGap hm _ q eq w h l

theorem tailTwo (hm : 2 ≤ m) (q : Fin m) (even : q.val%2=0) (w : W)
    (h : cnt hm ((T hm).step (z hm) 1) w 1=0)
    (l : cnt hm ((T hm).step (z hm) 1) w 0 ≤ 2) (s : Fin m) :
    run (changeLoop hm q) s (1::w) = run (T hm) s (1::w) := by
  have lt : ((T hm).step (z hm) 1).val ≤ ((T hm).step s 1).val := by
    change (m*1+0)/2 ≤ (m*1+s.val)/2
    omega
  rw [run,run,show (changeLoop hm q).step s 1 = (T hm).step s 1 by simp [changeLoop]]
  exact congrArg (List.cons ((T hm).out s 1)) (tailEqual hm _ _ _ lt even w h l)
end Multiply.LoopRivals
