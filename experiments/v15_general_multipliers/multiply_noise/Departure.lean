import LoopRivals
namespace Multiply.LoopRivals
variable {m : Nat}

/-- Starting from carry zero with a single departure still to be read:
    the initial run of zeros spends a known part of the loop quota. -/
private theorem zeroBlock (hm : 2 ≤ m) (w : W) (h : cnt hm (z hm) w 1 = 1) :
    ∃ (n : Nat) (v : W), w = List.replicate n 0 ++ (1::v) ∧
      cnt hm (z hm) w 0 = n + cnt hm ((T hm).step (z hm) 1) v 0 ∧
      cnt hm ((T hm).step (z hm) 1) v 1 = 0 := by
  induction w with
  | nil => simp [cnt,trace] at h
  | cons x w ih =>
    have casesX : x=0 ∨ x=1 := by omega
    rcases casesX with rfl|rfl
    · have a : cnt hm (z hm) (0::w) 0 = cnt hm (z hm) w 0 + 1 := by
        simp [cnt,trace]
      have b : cnt hm (z hm) w 1 = 1 := by
        simpa [cnt,trace] using h
      obtain ⟨n,v,r,e,g⟩ := ih b
      refine ⟨n+1,v,?_,?_,g⟩
      · rw [List.replicate_succ,List.cons_append,r]
      · omega
    · refine ⟨0,w,rfl,?_,?_⟩
      · simp [cnt,trace]
      · simpa [cnt,trace] using h

/-- Skip steps outside carry zero, which no modified loop can affect.
    At the first return, record the number of loops before the final departure. -/
theorem decompose (hm : 2 ≤ m) (s : Fin m) (w : W) (p : pressure hm s w)
    (c0 : cnt hm s w 0 = 3) (c1 : cnt hm s w 1 = 1) :
    ∃ (n : Nat) (v : W), n ≤ 3 ∧ pressure hm (z hm) (List.replicate n 0 ++ (1::v)) ∧
      cnt hm ((T hm).step (z hm) 1) v 0 = 3 - n ∧
      cnt hm ((T hm).step (z hm) 1) v 1 = 0 := by
  induction w generalizing s with
  | nil => simp [cnt,trace] at c1
  | cons x w ih =>
    by_cases e : s=z hm
    · subst s
      obtain ⟨n,v,r,u,f⟩ := zeroBlock hm (x::w) c1
      exact ⟨n,v,by omega,r ▸ p,by omega,f⟩
    · have f (y : Fin 2) : cnt hm s (x::w) y = cnt hm ((T hm).step s x) w y := by
        have ne : (z hm,y) ≠ (s,x) := fun q => e (congrArg Prod.fst q).symm
        unfold cnt
        rw [trace,List.count_cons_of_ne ne]
      rw [f] at c0 c1
      exact ih _ (dropOne hm _ _ _ (fun q => e q.1) p) c0 c1
#print axioms decompose
end Multiply.LoopRivals
