import HallTail
/-!
各行 r で、どの状態からも r へ到達する桁を ⌊b/m⌋−1 個確保する。
部分集合 S に対応する桁全体が §8 の置換における内側となる。
-/
namespace Coverage
open Multiplication
open scoped Classical
noncomputable section

variable {b m : Nat}
private def slot (b m r j : Nat) := r*b/m + 1 + j
private theorem slot_bounds (hm : 0<m) (r : Fin m) (i : Fin (b/m-1)) :
    r.val * b ≤ m * slot b m r.val i.val ∧ m * slot b m r.val i.val + m ≤ r.val*b + b := by
  have h1 := Nat.div_add_mod (r.val*b) m
  have h2 := Nat.mod_lt (r.val*b) hm
  have h3 := Nat.mul_div_le b m
  have h4 := Nat.mul_le_mul_left m (show i.val+2 ≤ b/m by have := i.isLt;omega)
  rw [Nat.mul_add,Nat.mul_two] at h4
  unfold slot
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega
private def code (hm : 0<m) (b : Nat) (x : Fin m × Fin (b/m-1)) : Fin b :=
  ⟨slot b m x.1.val x.2.val,by
    have v := (slot_bounds hm x.1 x.2).2
    have u := Nat.mul_le_mul_right b (Nat.succ_le_of_lt x.1.isLt)
    rw [Nat.succ_mul] at u
    apply Nat.lt_of_mul_lt_mul_left (a:=m)
    omega⟩
private theorem code_hit (hm : 0<m) (hb : m ≤ b) (x : Fin m × Fin (b/m-1)) (r : Fin m) :
    (times b m hm hb).next r (code hm b x) = x.1 := by
  obtain ⟨l,u⟩ := slot_bounds hm x.1 x.2
  have h := r.isLt
  apply Fin.ext
  change (m * slot b m x.1.val x.2.val + r.val)/b = x.1.val
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul];omega

theorem digit_cut (hm : 0<m) (hb : m ≤ b) (S : Fin m → Prop) :
    let k := cnt (digits m) S
    ∃ T U : List (Fin b), Cut T U ∧ T.length*m ≤ k*b ∧ k*b ≤ T.length*m+2*(m*m) ∧
      T.length+U.length=b ∧ ∀ i ∈ T, ∀ r, S ((times b m hm hb).next r i) := by
  let rows := sub (digits m) S
  let d := b/m-1
  let T := (product rows (digits d)).map (code hm b)
  let U := sub (digits b) (fun i => i ∉ T)
  have h : T.Nodup := by
    apply map_nd (product_nodup (nd_sub (digits_nodup _) _) (digits_nodup _))
    intro x _ y _ he
    have eq : x.1 = y.1 := by
      rw [← code_hit hm hb x ⟨0,hm⟩,he,code_hit]
    have e := congrArg Fin.val he
    change slot b m x.1.val x.2.val = slot b m y.1.val y.2.val at e
    unfold slot at e
    rw [eq] at e
    exact Prod.ext eq (Fin.ext (Nat.add_left_cancel e))
  have cut : Cut T U := by
    refine ⟨h,fun i hi => (mem_sub.mp hi).2,?_⟩
    intro i;by_cases z : i ∈ T
    · exact Or.inl z
    · exact Or.inr (mem_sub.mpr ⟨mem_digits _ i,z⟩)
  have t : T.length = cnt (digits m) S * d := by
    unfold T rows;rw [List.length_map,product_length,digits_length,len_sub]
  have len : T.length+U.length = b := by
    have e : (sub (digits b) (fun i => i ∈ T)).Perm T := by
      apply Recipe.perm_of_nodup (nd_sub (digits_nodup _) _) h
      intro i;simp only [mem_sub,mem_digits,true_and]
    have e1 := e.length_eq
    rw [len_sub] at e1
    unfold U;rw [len_sub,← e1,cnt_compl,digits_length]
  have lower : d*m ≤ b := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left m (Nat.sub_le _ 1)) (Nat.mul_div_le b m)
  have upper : b ≤ d*m+2*m := by
    have h0 := Nat.div_add_mod b m
    have h1 := Nat.mod_lt b hm
    have h2 := Nat.mul_le_mul_left m (show b/m ≤ d+1 by unfold d;omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m d] at h2
    omega
  refine ⟨T,U,cut,?_,?_,len,?_⟩
  · rw [t,Nat.mul_assoc];exact Nat.mul_le_mul_left _ lower
  · rw [t,Nat.mul_assoc]
    have h1 := Nat.mul_le_mul_left (cnt (digits m) S) upper
    have h2 := cnt_max (digits m) S
    rw [digits_length] at h2
    rw [Nat.mul_add,Nat.mul_left_comm _ 2] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right m h2)) _)
  · intro i hi r
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    rw [code_hit]
    exact (mem_sub.mp (mem_product.mp hx).1).2

#print axioms digit_cut
end
end Coverage
