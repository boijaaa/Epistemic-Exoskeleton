import WideLower
namespace Multiply.LoopRivals
variable {m : Nat}
abbrev W := List (Fin 2)
abbrev T (hm : 2 ≤ m) := machine (by decide : 2 ≤ 2) hm
abbrev z (hm : 2 ≤ m) : Fin m := ⟨0,by omega⟩
def changeLoop (hm : 2 ≤ m) (q : Fin m) : Machine 2 m where
  out := (T hm).out
  step c x := if c=z hm ∧ x=0 then q else (T hm).step c x

@[simp] theorem zeroStep (hm : 2 ≤ m) : (T hm).step (z hm) 0 = z hm := by
  apply Fin.ext
  change (m*0+0)/2=0
  simp

theorem shifted (hm : 2 ≤ m) (q s : Fin m) (j : Nat) (e : s.val=2^j) :
    ∃ u, run (changeLoop hm q) s u ≠ run (T hm) (z hm) u := by
  induction j generalizing s with
  | zero =>
    refine ⟨[0], ?_⟩
    intro h
    rw [run,run] at h
    have a := congrArg Fin.val (List.cons.inj h).1
    change (m*0+s.val)%2=(m*0+0)%2 at a
    simp [e] at a
  | succ j ih =>
    have neq : s ≠ z hm := by
      have v : 0 < 2^(j+1) := Nat.pow_pos (by decide)
      intro a;rw [a] at e;change 0=_ at e;omega
    have step : ((changeLoop hm q).step s 0).val=2^j := by
      simp only [changeLoop,neq,false_and,if_false]
      change (m*0+s.val)/2=2^j
      rw [e,Nat.pow_succ];omega
    obtain ⟨u,h⟩ := ih _ step
    refine ⟨0::u,fun a => h ?_⟩
    rw [run,run,zeroStep] at a
    exact (List.cons.inj a).2

def pressure (hm : 2 ≤ m) (s : Fin m) (w : W) :=
  ∀ (q : Fin m) (j : Nat), q.val=2^j →
  3 ≤ distance (run (changeLoop hm q) s w) (run (T hm) s w)

theorem start (hm : 2 ≤ m) (w : W) (h : robust (T hm) (z hm) w 1) :
    pressure hm (z hm) w := by
  intro q j e
  apply Nat.le_of_not_lt;intro small
  obtain ⟨y,l,u,v⟩ := mid (run (changeLoop hm q) (z hm) w)
    (run (T hm) (z hm) w) 1 (by simp [len]) (by omega)
  have a := h y (l.trans (len _ _ _)) v (changeLoop hm q) u
  obtain ⟨t,neq⟩ := shifted hm q q j e
  have b := a (0::t)
  rw [run,run,zeroStep] at b
  apply neq
  simpa [changeLoop] using (List.cons.inj b).2

abbrev cnt (hm : 2 ≤ m) (s : Fin m) (w : W) (x : Fin 2) :=
  (trace (T hm) s w).count (z hm,x)

theorem add (hm : 2 ≤ m) (s : Fin m) (u v : W) (x : Fin 2) :
    cnt hm s (u++v) x = cnt hm s u x + cnt hm (endAt (T hm) s u) v x := by
  induction u generalizing s with
  | nil => simp [cnt,trace,endAt]
  | cons a u ih =>
    unfold cnt at *
    rw [List.cons_append,trace,List.count_cons,trace,List.count_cons,endAt,ih]
    omega

theorem dropOne (hm : 2 ≤ m) (s : Fin m) (x : Fin 2) (w : W)
    (ne : ¬ (s=z hm ∧ x=0)) (p : pressure hm s (x::w)) :
    pressure hm ((T hm).step s x) w := by
  intro q j e
  have h := p q j e
  rw [run,run,distance] at h
  simpa [changeLoop,ne] using h

theorem drop (hm : 2 ≤ m) (s : Fin m) (u v : W)
    (c : cnt hm s u 0=0) (p : pressure hm s (u++v)) :
    pressure hm (endAt (T hm) s u) v := by
  induction u generalizing s with
  | nil => exact p
  | cons x u ih =>
    have ne : ¬(s=z hm ∧ x=0) := by
      rintro ⟨rfl,rfl⟩;simp [cnt,trace] at c
    have h : (z hm,(0 : Fin 2)) ≠ (s,x) :=
      fun e => ne ⟨(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
    unfold cnt at c
    rw [trace,List.count_cons_of_ne h] at c
    exact ih _ c (dropOne hm s x (u++v) ne p)
end Multiply.LoopRivals
