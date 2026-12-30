import Stretch
import OddFamily

/-! §7. The odd-base partitions grow at the prescribed cut, including the
    narrowest seed b = 2*cut-1. The two sides alternate in row order. -/
namespace Strip
open Rigid Rigid.OddStrip

def oddStart (r : Nat) : Nat :=
  if r=0 then 1 else if (r-1)/2=0 then (a ((r-1)%2) 4)%2 else (b ((r-1)%2) 1)%2

variable {n cut m r s d q : Nat}

private theorem shiftA (small : a s r < cut) : put cut q (a s r) = a s r :=
  if_pos small

private theorem shiftB (wide : 8 ≤ cut) (old : 2*cut ≤ n+1) (hs : s ≤ 1) (ne : q%2=0)
    (bound : 2*d+s ≤ cut) :
    put cut q (b s (n/2-d+1)) = b s ((n+q)/2-d+1) := by
  unfold put b
  split <;> omega

private theorem shiftEdges (wide : 8 ≤ cut) (old : 2*cut ≤ n+1) (hs : s ≤ 1) (ne : q%2=0)
    (bound : 2*d+s ≤ cut) (u : d ≠ 0) :
    edges ((n+q)/2) s d = (edges (n/2) s d).map (List.map (put cut q)) := by
  have keep (i : Nat) (hi : 1 ≤ i) (w : i ≤ d ∨ i ≤ 3) :
      put cut q (a s i) = a s i := shiftA (by unfold a;omega)
  have a1 := keep 1 (by decide) (by omega)
  have a2 := keep 2 (by decide) (by omega)
  have a3 := keep 3 (by decide) (by omega)
  have endB : put cut q (b s (n/2)) = b s ((n+q)/2) := by
    unfold put b
    split <;> omega
  unfold edges
  by_cases x : d = 1
  · simp only [if_pos x,List.map_cons,List.map_nil,a1]
  by_cases y : d = 2
  · simp only [if_neg x,if_pos y,List.map_cons,List.map_nil,a1,a2]
  by_cases z : d = 3
  · simp only [if_neg x,if_neg y,if_pos z,List.map_cons,List.map_nil,a1,a2,a3,endB]
  have ad := keep d (by omega) (by omega)
  simp only [if_neg x,if_neg y,if_neg z,List.map_cons,List.map_nil,a1,ad,mid,
    shiftB wide old hs ne bound,List.map_map]
  have fixed : (List.range (d-2)).map (put cut q ∘ (fun i => a s (i+2))) =
      (List.range (d-2)).map (fun i => a s (i+2)) :=
    List.map_congr_left (fun i hi => keep _ (by omega) (by have := List.mem_range.mp hi;omega))
  rw [fixed]

/-- Every odd row from §5 satisfies the growth criterion. -/
theorem odd_rows (wide : 8 ≤ cut) (par : cut%2=0)
    (old : 2*cut ≤ n+1) (cover : m ≤ cut+2) :
    RowsAt cut family n m oddStart := by
  intro r hr
  by_cases z : r=0
  · subst r
    exact ⟨1,1,0,[],⟨wide,par,old,by omega,by omega,by omega,by decide⟩,rfl,rfl,
      fun _ _ _ => rfl⟩
  obtain ⟨s,d,hs,rfl⟩ := decomp z
  have num : 2*d+s ≤ cut := by unfold side at hr;omega
  have bit : oddStart (side s d) =
      (if d=0 then (a s 4)%2 else (b s 1)%2) := by
    unfold oddStart side
    rw [if_neg (by omega),show (2*d+1+s-1)%2=s by omega,
      show (2*d+1+s-1)/2=d by omega]
  by_cases h : d=0
  · rw [if_pos h] at bit
    refine ⟨a s 4,0,0,[[a s 1,a s 3],[a s 2]],
      ⟨wide,par,old,by omega,by omega,by unfold a;omega,by decide⟩,bit,?_,?_⟩
    · rw [family_side _ hs,strip,if_pos h]
    · intro j _ _
      rw [family_side _ hs,strip,if_pos h]
      simp only [List.map_cons,List.map_nil,shiftA (show a s 1 < cut by unfold a;omega),
        shiftA (show a s 2 < cut by unfold a;omega),shiftA (show a s 3 < cut by unfold a;omega)]
  rw [if_neg h] at bit
  refine ⟨b s 1,2*d-1+2*s,1-s,edges (n/2) s d,
    ⟨wide,par,old,by omega,by unfold b;omega,by unfold b;omega,by omega⟩,bit,?_,?_⟩
  · rw [family_side _ hs,strip,if_neg h]
  · intro j ne _
    rw [family_side _ hs,strip,if_neg h,shiftEdges wide old hs ne num h]

theorem odd_growth (wide : 8 ≤ cut) (par : cut%2=0)
    (old : 2*cut ≤ n+1) (cover : m ≤ cut+2) :
    StretchAt cut family n m oddStart := growsAt (odd_rows wide par old cover)

#print axioms odd_growth
end Strip
