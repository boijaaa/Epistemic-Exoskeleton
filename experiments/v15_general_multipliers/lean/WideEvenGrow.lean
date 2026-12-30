import WideEven
import Insert
import Start

/-! Compatibility of the families of sections 5 and 6 with the extension
    operator at cut max(8,2 floor((m-1)/2)).  Lists use the same positions
    as the original construction, independent of which digit occupies them. -/
namespace Wide
open Rigid Strip
variable {a r m L n d s : Nat}

def gap (m : Nat) := max 8 (2*((m-1)/2))
theorem bounds (hm : 9 ≤ m) :
    8 ≤ gap m ∧ gap m % 2 = 0 ∧ gap m ≤ m ∧ m ≤ gap m + 2 := by
  unfold gap; omega

theorem left (h : a < L) : put L n a = a := if_pos h
theorem right (h : L ≤ a) : put L n a = a+n := if_neg (by omega)

open Rigid.EvenStrip in
theorem moveC (h : 2*d ≤ L) (lo : 5 ≤ d) (w : 2*L ≤ a) :
    (C a d).map (put L n) = C (a+n) d := by
  have ea (i : Nat) (hi : i ≤ d) : put L n (A a i) = A (a+n) i := by
    unfold A; rw [right (by omega)]; omega
  simp only [C,List.map_cons,List.map_map,ea 1 (by omega),ea 2 (by omega),ea 3 (by omega)]
  congr 3
  apply List.map_congr_left
  intro i hi
  exact ea _ (by have := List.mem_range.mp hi;omega)

open Rigid.EvenStrip in
theorem moveD (h : 2*d ≤ L) (lo : 5 ≤ d) (w : 2*L ≤ a) :
    (D a d).map (put L n) = D (a+n) d := by
  have ea (i : Nat) (hi : i ≤ d) : put L n (B a i) = B (a+n) i := by
    unfold B; rw [right (by omega)]; omega
  simp only [D,List.map_cons,List.map_map,ea 1 (by omega)]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact ea _ (by have := List.mem_range.mp hi;omega)

def bits (r : Nat) :=
  if r < 10 then evenBits r else if r%2 = 0 then 1 else 0

private theorem firstRows (w : 2*L ≤ a) (lo : 8 ≤ L) (par : L%2=0) :
    RowsAt L ev a 10 bits := by
  intro r hr
  have back (n i : Nat) (h : i ≤ 7) : put L n (a-i) = a+n-i := by
    rw [right (by omega)]; omega
  have splitR : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases splitR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  case' inl =>
    refine ⟨1,5,0,[[a-3],[a-5,a-1]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inl =>
    refine ⟨1,3,0,[[a-3,a-1]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inl =>
    refine ⟨2,5,1,[[a-6],[a-4],[1,a-2,a-1]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inl =>
    refine ⟨1,1,0,[],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inr.inl =>
    refine ⟨2,1,0,[],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inr.inr.inl =>
    refine ⟨2,3,0,[[a-2]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inr.inr.inr.inl =>
    refine ⟨2,0,7,[[a-4,a-2],[a-6,a-1]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inr.inr.inr.inr.inl =>
    refine ⟨1,0,6,[[a-1],[2,a-5,a-3]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    refine ⟨1,7,0,[[a-5],[a-7,a-3,a-1]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  case' inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    refine ⟨2,7,0,[[a-6,a-2]],⟨lo,par,by omega,by omega,by omega,by omega,by decide⟩,rfl,rfl,?_⟩
  all_goals
    intro n _ _
    simp only [List.map_cons,List.map_nil,back n 1 (by decide),back n 2 (by decide),
      back n 3 (by decide),back n 4 (by decide),back n 5 (by decide),back n 6 (by decide),
      back n 7 (by decide),left (show 1 < L by omega),left (show 2 < L by omega)] <;> rfl

open Rigid.EvenStrip in
theorem evRows (w : 2*L ≤ a) (lo : 8 ≤ L) (par : L%2=0) (size : m≤L+2) :
    RowsAt L ev a m bits := by
  intro r hr
  by_cases old : r < 10
  · exact firstRows w lo par r old
  have hd : 5 ≤ r/2 := by omega
  have span : 2*(r/2) ≤ L := by omega
  by_cases t : r%2 = 0
  · refine ⟨1,2*(r/2)-1,0,[C a (r/2)],⟨lo,par,by omega,by omega,by omega,by omega,by omega⟩,
      by simp [bits,old,t],by simp [ev,old,t],?_⟩
    intro n _ _
    simp only [ev,if_neg old,if_pos t,List.map_cons,List.map_nil,moveC span hd w]
  · refine ⟨2,2*(r/2)-1,0,[D a (r/2)],⟨lo,par,by omega,by omega,by omega,by omega,by omega⟩,
      by simp [bits,old,t],by simp [ev,old,t],?_⟩
    intro n _ _
    simp only [ev,if_neg old,if_neg t,List.map_cons,List.map_nil,moveD span hd w]

theorem evGrow (w : 2*L ≤ a) (lo : 8 ≤ L) (par : L%2=0) (size : m≤L+2) :
    Strip.StretchAt L Wide.ev a m Wide.bits := growsAt (evRows w lo par size)

#print axioms evGrow
end Wide
