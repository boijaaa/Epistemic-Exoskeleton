import Arbitrary
import Representatives
import Quota

/-! The one-state case covers multiplication by zero and one.
    For doubling, position zero anchors both rows. Each other
    position has precisely one free singleton. -/
namespace AllBases
open Multiplication

theorem one_state {b : Nat} (hb : 2 ≤ b) (M : Machine (Fin 1) (Fin b) (Fin b)) :
    Shortest (EnoughByAnswer M ⟨0,by decide⟩) b := by
  let z : Fin 1 := ⟨0,by decide⟩
  have fin (r : Fin 1) : r = z := Fin.ext (by change r.val = 0; omega)
  have eq (N : Machine (Fin 1) (Fin b) (Fin b)) (w : List (Fin b)) :
      answer N z w = answer M z w ↔ ∀ i ∈ w, N.out z i = M.out z i := by
    induction w with
    | nil => simp [answer]
    | cons x xs ih => rw [answer,answer,fin (N.next z x),fin (M.next z x)]
                      simp [ih]
  refine ⟨?_,digits b,digits_length b,?_⟩
  · intro w h
    apply Nat.le_trans (Nat.le_of_eq (digits_length b).symm)
    apply length_le_of_subset _ _ (digits_nodup b)
    intro p _
    apply Classical.byContradiction
    intro miss
    let v : Fin b := if (M.out z p).val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have diff : v ≠ M.out z p := by
      intro e
      have t := congrArg Fin.val e
      unfold v at t; split at t <;> simp at t <;> omega
    let N : Machine (Fin 1) (Fin b) (Fin b) :=
      ⟨M.next,fun r q => if q=p then v else M.out r q⟩
    have good : answer N z w = answer M z w := (eq N w).mpr fun i hi =>
      if_neg (fun e => miss ((show i=p from e) ▸ hi))
    have e := (eq N [p]).mp (h N good [p]) p (by simp)
    exact diff (by simpa [N] using e)
  · intro N h w
    exact (eq N w).mpr fun i _ => (eq N _).mp h i (mem_digits _ _)

def simple (b m : Nat) (hb : 2≤b) : Machine (Fin 1) (Fin b) (Fin b) :=
  ⟨fun _ _ => ⟨0,by decide⟩,fun _ p => ⟨m*p.val%b,Nat.mod_lt _ (by omega)⟩⟩

theorem times01 (b m : Nat) (hb : 2 ≤ b) (_hm : m ≤ 1) :
    Shortest (EnoughByAnswer (simple b m hb) ⟨0,by decide⟩) b := one_state hb _

open DigitLift
private def side (b i : Nat) : Nat := if 2*i+1 < b then 0 else 1
private def points (b : Nat) : List Scene :=
  (1,0) :: (0,b-1) :: (List.range (b-1)).map (fun i => (side b i,i))

private theorem listed {b : Nat} (_h : 3 ≤ b) (r i : Nat) :
    (r,i) ∈ points b ↔ (r=1 ∧ i=0) ∨ (r=0 ∧ i=b-1) ∨ (i<b-1 ∧ side b i=r) := by
  simp [points, and_comm,eq_comm,and_left_comm,and_assoc]
private theorem pts_valid {b : Nat} (h : 3 ≤ b) :
    valid 2 b (points b) := by
  rintro ⟨r,i⟩ e
  rw [listed h] at e
  unfold side at e; simp only; split at e <;> omega
private theorem pts_nd {b : Nat} (h : 3 ≤ b) : (points b).Nodup := by
  have aux : ((List.range (b-1)).map (fun i => (side b i,i))).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) (List.nodup_range _)
  unfold side at aux
  simp [points,List.nodup_cons,aux,side,show 1<b by omega]

private theorem pts_bal {b : Nat} (h : 3 ≤ b) : balanced 2 b (points b) := by
  let L := (List.range (b-1)).map (fun i => (side b i,i))
  have e : L.map (target 2 b) = L.map Prod.fst := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have t := List.mem_range.mp hi
    change (2*i+side b i)/b = side b i
    unfold side
    split
    · exact Nat.div_eq_of_lt (by omega)
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have a : target 2 b (1,0) = 0 := Nat.div_eq_of_lt (by change 2*0+1 < b; omega)
  have d : target 2 b (0,b-1) = 1 := by
    change (2*(b-1)+0)/b = 1
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  intro r _
  unfold freq; simp only [List.count_eq_countP]; apply List.Perm.countP_eq
  change (((1,0)::(0,b-1)::L).map (target 2 b)).Perm (((1,0)::(0,b-1)::L).map Prod.fst)
  rw [List.map_cons,List.map_cons,a,d,e,List.map_cons,List.map_cons]
  exact List.Perm.swap _ _ _


theorem times2 (b : Nat) (h : 2<b) :
    Shortest (EnoughByAnswer (times b 2 (by decide) (by omega)) ⟨0,by decide⟩) (3*b) := by
  have hb : 3 ≤ b := h
  let z : Fin b := ⟨0,by omega⟩
  let chosen := fun x : Fin 2 × Fin b => (x.1.val,x.2.val) ∈ points b
  have zero (r : Fin 2) : chosen (r,z) := by
    change (r.val,0) ∈ points b
    rw [listed hb]
    unfold side; split <;> omega
  let f := fun x : Fin 2 × Fin b =>
    if (x.1.val,x.2.val) ∈ points b then x else (x.1,z)
  have fix (x : Fin 2 × Fin b) : f x = x ↔ chosen x := by
    unfold f chosen
    split <;> rename_i hx
    · exact iff_of_true rfl hx
    · apply iff_of_false _ hx
      intro e
      have t := zero x.1
      rw [e] at t
      exact hx t
  refine ⟨?_,?_⟩
  · intro w hw
    have := times_lower_even b 2 1 (by decide) (by omega) rfl 0 (by omega) w hw
    omega
  have len : 3*b = 1+2*2*b-(points b).length := by simp [points]; omega
  rw [len]
  refine Representatives.realize (by decide) (by omega) f z ?_ ?_ ?_ ?_
    (quota_of_list (by decide) (by omega) f _ (pts_valid hb) (pts_nd hb) (pts_bal hb) fix)
  · intro x; unfold f; split <;> rfl
  · intro x
    apply (fix _).mpr
    unfold f; split
    · assumption
    · exact zero _
  · intro r
    by_cases hr : r.val=0
    · refine ⟨⟨b-2,by omega⟩,fun e => ?_⟩
      have t : (r.val,b-2) ∈ points b := (fix _).mp e
      rw [listed hb] at t
      unfold side at t; split at t <;> omega
    · refine ⟨⟨b-1,by omega⟩,fun e => ?_⟩
      have t : (r.val,b-1) ∈ points b := (fix _).mp e
      rw [listed hb] at t; omega

  · intro σ hz inj same p r
    by_cases hp : p.val = 0
    · rw [show p=z from Fin.ext hp]; exact hz _
    have forced (u : Fin 2) (hn : ¬chosen (u,p)) : σ p u = u := by
      have he : f (u,p)=(u,z) := if_neg hn
      have e := same (u,p)
      rw [he] at e
      exact e.trans (hz _)
    by_cases e : chosen (r,p)
    · let s : Fin 2 := ⟨1-r.val,by omega⟩
      have ne : r.val ≠ s.val := by change r.val ≠ 1-r.val; omega
      have hn : ¬chosen (s,p) := by
        intro hs
        change (r.val,p.val) ∈ points b at e
        change (s.val,p.val) ∈ points b at hs
        rw [listed hb] at e hs
        omega
      have hq : (σ p r).val ≠ s.val := fun he => ne (congrArg Fin.val
        (inj p r s ((Fin.ext he).trans (forced s hn).symm)))
      exact Fin.ext (by omega)
    · exact forced r e

#print axioms times01
#print axioms times2
end AllBases
