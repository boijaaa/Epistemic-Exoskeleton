import Forced
namespace Multiply.Force
variable {b m : Nat}

/-- Over a maximal-output prefix the offset carry c+1 evolves according to
    b*(next+1) = m*x + c+1. Iterating gives a modular orbit. -/
private theorem orbit (hb : 2 ≤ b) (hm : 2 ≤ m) (s : Fin m)
    (w : List (Fin b)) (n j : Nat) (h : maximal (machine hb hm) s w n) (l : j ≤ n) :
    ∃ a : Nat, b^j * ((endAt (machine hb hm) s (w.take j)).val+1) = m*a+s.val+1 := by
  let M := machine hb hm
  induction j generalizing s w n with
  | zero => exact ⟨0,by simp [endAt]⟩
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases w with
      | nil => simp [maximal] at h
      | cons x w =>
        rw [maximal] at h
        obtain ⟨a,e⟩ := ih _ _ _ h.2 (by omega)
        have step : b*((M.step s x).val+1) = m*x.val+s.val+1 := by
          have q := Nat.div_add_mod (m*x.val+s.val) b
          have o := h.1
          change (m*x.val+s.val)%b=b-1 at o
          change b*((m*x.val+s.val)/b+1)=m*x.val+s.val+1
          rw [Nat.mul_succ]
          omega
        refine ⟨b*a+x.val,?_⟩
        rw [List.take_succ_cons,endAt,Nat.pow_succ',Nat.mul_assoc,e,Nat.add_assoc (m*a),
            Nat.mul_add,step,Nat.mul_left_comm b m a,Nat.mul_add m]
        omega

/-- During the forced part of any successful example, the carry returns
    to zero at precisely the exponents j with m dividing b^j - 1. -/
theorem return_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (k D : Nat) (hk : 1 ≤ k) (lo : b^D<m)
    (w : List (Fin b)) (h : robust (machine hb hm) ⟨0,by omega⟩ w k)
    (j : Nat) (l : j ≤ 2*k+D) :
    (endAt (machine hb hm) ⟨0,by omega⟩ (w.take j)).val=0 ↔ m ∣ b^j-1 := by
  obtain ⟨a,e⟩ := orbit hb hm _ w _ j (required hb hm k D hk lo w h) l
  let c := endAt (machine hb hm) ⟨0,by omega⟩ (w.take j)
  change b^j * (c.val+1)=m*a+0+1 at e
  change c.val=0 ↔ _
  constructor
  · intro z
    rw [z,Nat.zero_add,Nat.mul_one] at e
    exact ⟨a,by omega⟩
  · intro dvd
    have u := Nat.dvd_mul_right m a
    have v : m ∣ (b^j-1)*(c.val+1) := by
      obtain ⟨d,eq⟩ := dvd
      exact ⟨d*(c.val+1),by rw [eq,Nat.mul_assoc]⟩
    have q := Nat.pow_pos (by omega : 0 < b) (n:=j)
    have p : m*a=(b^j-1)*(c.val+1)+c.val := by
      rw [Nat.mul_sub_right_distrib,Nat.one_mul]
      have le := Nat.mul_le_mul_right (c.val+1) (show 1 ≤ b^j from q)
      rw [Nat.one_mul] at le
      omega
    rw [p] at u
    have vc := (Nat.dvd_add_iff_right v).mpr u
    by_cases z : c.val=0
    · exact z
    have := Nat.le_of_dvd (by omega : 0<c.val) vc
    omega
#print axioms return_iff

/-- In base two, among the first D+1 positions, returning to zero after
    reading any nonempty prefix is possible only in the Mersenne family. -/
theorem binary_return (hm : 2 ≤ m) (k D : Nat) (hk : 1 ≤ k) (lo : 2^D<m)
    (w : List (Fin 2)) (h : robust (machine (by decide : 2 ≤ 2) hm) ⟨0,by omega⟩ w k)
    (j : Nat) (hj : 1 ≤ j) (l : j ≤ D+1) :
    (endAt (machine (by decide : 2 ≤ 2) hm) ⟨0,by omega⟩ (w.take j)).val=0 ↔
      j=D+1 ∧ m+1=2^(D+1) := by
  rw [return_iff (by decide : 2 ≤ 2) hm k D hk lo w h j (by omega)]
  constructor
  · intro dv
    have nt := Nat.pow_le_pow_right (by decide : 2>0) hj
    rw [Nat.pow_one] at nt
    have g := Nat.le_of_dvd (by omega : 0<2^j-1) dv
    have e : j=D+1 := by
      by_cases a : j≤D
      · have := Nat.pow_le_pow_right (by decide : 2>0) a
        omega
      omega
    subst j
    obtain ⟨d,eq⟩ := dv
    have de : d ≤ 1 := by
      apply Nat.le_of_not_lt
      intro v
      have := Nat.mul_le_mul_left m (show 2≤d from v)
      rw [Nat.pow_succ] at eq
      omega
    have dne : d≠0 := by intro vz;rw [vz,Nat.mul_zero] at eq;omega
    rw [show d=1 by omega,Nat.mul_one] at eq
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,e⟩
    rw [←e,Nat.add_sub_cancel]; exact Nat.dvd_refl _
#print axioms binary_return
end Multiply.Force
