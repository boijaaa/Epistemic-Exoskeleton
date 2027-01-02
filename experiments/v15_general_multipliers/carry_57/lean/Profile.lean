import Boundary
namespace Boundary
open Multiplication BoundaryBridge

theorem totals {b : Nat} (R : List (Fin 10 × Fin b)) (T : List (Fin 10)) (ht : T.Nodup) :
    (restricted R T).length = Multiplication.total (T.map fun r => (restricted R [r]).length) := by
  induction T with
  | nil => simp [restricted, Multiplication.total]
  | cons r T ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp ht
    rw [Twenty.add_row _ hn, ih ht]; rfl

set_option maxHeartbeats 1000000 in
theorem profile {b h : Nat} (hb : b = 2*h) (hh : 6 ≤ h) {p0 : Fin b}
    {f : Fin 10 × Fin b → Fin 10 × Fin b} {R : List (Fin 10 × Fin b)}
    (hg : Groups f R) (hR : RigidNames p0 f) (hr : 10*h ≤ R.length + 3) :
    ∃ T : List (Fin 10), T.Perm (digits 10) ∧
      T.map (fun r => (restricted R [r]).length) = [h,h,h,h,h,h,h,h-1,h-1,h-1] := by
  let g := fun r => (restricted R [r]).length
  let cmp := fun a c => decide (g c ≤ g a)
  let T := (digits 10).mergeSort cmp
  have ht : T.Perm (digits 10) := List.mergeSort_perm _ _
  have hl : T.length = 10 := ht.length_eq.trans (digits_length _)
  have hn := ht.symm.nodup (digits_nodup 10)
  have hsorted : List.Pairwise (fun a c => cmp a c = true) T :=
    List.sorted_mergeSort (le:=cmp)
      (by intro a c d; simp [cmp];omega)
      (by intro a c; simp [cmp];omega) _
  have h6 := parity_subset hg hR (hn.sublist (List.take_sublist 6 T)) (k:=3)
    (by rw [List.length_take,hl];decide) 2 (by omega)
  have h8 := parity_subset hg hR (hn.sublist (List.take_sublist 8 T)) (k:=4)
    (by rw [List.length_take,hl];decide) 2 (by omega)
  rw [totals _ _ (hn.sublist (List.take_sublist _ _))] at h6 h8
  have he : restricted R T = R := List.filter_eq_self.mpr
    (fun x _ => decide_eq_true (ht.mem_iff.mpr (mem_digits _ x.1)))
  have hsum := totals R T hn
  rw [he] at hsum
  refine ⟨T,ht,?_⟩
  generalize T = U at hl hsorted h6 h8 hsum ⊢
  obtain _|⟨x0,U⟩ := U
  · simp at hl
  obtain _|⟨x1,U⟩ := U
  · simp at hl
  obtain _|⟨x2,U⟩ := U
  · simp at hl
  obtain _|⟨x3,U⟩ := U
  · simp at hl
  obtain _|⟨x4,U⟩ := U
  · simp at hl
  obtain _|⟨x5,U⟩ := U
  · simp at hl
  obtain _|⟨x6,U⟩ := U
  · simp at hl
  obtain _|⟨x7,U⟩ := U
  · simp at hl
  obtain _|⟨x8,U⟩ := U
  · simp at hl
  obtain _|⟨x9,U⟩ := U
  · simp at hl
  simp at hl
  subst U
  obtain ⟨r0,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge0 := of_decide_eq_true (r0 x1 (List.mem_cons_self _ _))
  obtain ⟨r1,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge1 := of_decide_eq_true (r1 x2 (List.mem_cons_self _ _))
  obtain ⟨r2,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge2 := of_decide_eq_true (r2 x3 (List.mem_cons_self _ _))
  obtain ⟨r3,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge3 := of_decide_eq_true (r3 x4 (List.mem_cons_self _ _))
  obtain ⟨r4,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge4 := of_decide_eq_true (r4 x5 (List.mem_cons_self _ _))
  obtain ⟨r5,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge5 := of_decide_eq_true (r5 x6 (List.mem_cons_self _ _))
  obtain ⟨r6,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge6 := of_decide_eq_true (r6 x7 (List.mem_cons_self _ _))
  obtain ⟨r7,hsorted⟩ := List.pairwise_cons.mp hsorted
  have ge7 := of_decide_eq_true (r7 x8 (List.mem_cons_self _ _))
  obtain ⟨r8,_⟩ := List.pairwise_cons.mp hsorted
  have ge8 := of_decide_eq_true (r8 x9 (List.mem_cons_self _ _))
  simp only [g,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,Multiplication.total] at *
  simp only [List.cons.injEq,and_true]
  omega
#print axioms profile

theorem forced {b h : Nat} (hb : b = 2*h) (hh : 6 ≤ h) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩ w)
    (hw' : w.length ≤ 15*b+4) :
    ∃ (p0 : Fin b) (f : Fin 10 × Fin b → Fin 10 × Fin b)
      (R : List (Fin 10 × Fin b)) (T : List (Fin 10)),
      Groups f R ∧ RigidNames p0 f ∧ R.length = 10*h-3 ∧ T.Perm (digits 10) ∧
      T.map (fun r => (restricted R [r]).length) = [h,h,h,h,h,h,h,h-1,h-1,h-1] := by
  have good := times_good b 10 (by decide) (by omega)
  obtain ⟨p0,w',f,R,rfl,hg,hf,hl⟩ := groups_of_example good
    (digits 10) (digits_nodup 10) (mem_digits 10) (digits b) (digits_nodup b) (mem_digits b)
    (by rw [digits_length]; omega) ⟨0,by omega⟩ hw
  have hR : RigidNames p0 f := by
    intro σ h0 hσ hrow
    exact only_name good hw σ h0 hσ fun t q q' h h' => hrow _ q q' (hf t q q' h h')
  rw [digits_length,digits_length] at hl
  obtain ⟨T,ht,he⟩ := profile hb hh hg hR (by omega)
  refine ⟨p0,f,R,T,hg,hR,?_,ht,he⟩
  have hi := parity_subset hg hR (digits_nodup 10) (k:=5) (by rw [digits_length]) 3 (by omega)
  have e : restricted R (digits 10) = R :=
    List.filter_eq_self.mpr fun ρ _ => decide_eq_true (mem_digits 10 ρ.1)
  rw [e] at hi;omega

theorem at12 (w : List (Fin 12))
    (hw : EnoughByAnswer (times 12 10 (by decide) (by decide)) ⟨0,by decide⟩ w)
    (hw' : w.length = 184) :
    ∃ (p0 : Fin 12) (f : Fin 10 × Fin 12 → Fin 10 × Fin 12)
      (R : List (Fin 10 × Fin 12)) (T : List (Fin 10)),
      Groups f R ∧ RigidNames p0 f ∧ R.length = 57 ∧ T.Perm (digits 10) ∧
      T.map (fun r => (restricted R [r]).length) = [6,6,6,6,6,6,6,5,5,5] :=
  forced (h:=6) rfl (by decide) w hw (by omega)

#print axioms forced
#print axioms at12
end Boundary
