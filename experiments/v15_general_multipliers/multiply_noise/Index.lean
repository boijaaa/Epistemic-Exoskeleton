import Allocate
namespace Multiply
variable {b m : Nat}
def number (a : Row b m) := m*a.2.val+a.1.val
def rowAt (hm : 2 ≤ m) (j : Fin m) (u : Fin b) : Row b m :=
  (⟨(b*j.val+u.val)%m,Nat.mod_lt _ (by omega)⟩,
   ⟨(b*j.val+u.val)/m,by
     apply (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
     have a := Nat.mul_le_mul_left b j.isLt
     rw [Nat.mul_succ] at a;omega⟩)
theorem numberAt (hm : 2 ≤ m) (j : Fin m) (u : Fin b) :
    number (rowAt hm j u) = b*j.val+u.val := Nat.div_add_mod _ _
theorem stepAt (hb : 2 ≤ b) (hm : 2 ≤ m) (j : Fin m) (u : Fin b) :
    rowOut (machine hb hm) (rowAt hm j u) = j := by
  apply Fin.ext
  change number (rowAt hm j u) / b = j.val
  rw [numberAt]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm];omega
  · rw [Nat.succ_mul,Nat.mul_comm j.val b];omega
theorem digitAt (hb : 2 ≤ b) (hm : 2 ≤ m) (j : Fin m) (u : Fin b) :
    (machine hb hm).out (rowAt hm j u).1 (rowAt hm j u).2 = u := by
  have q := Nat.div_add_mod (number (rowAt hm j u)) b
  have e := congrArg Fin.val (stepAt hb hm j u)
  change number (rowAt hm j u) / b = j.val at e
  rw [e] at q
  apply Fin.ext
  change number (rowAt hm j u) % b = u.val
  have := numberAt hm j u
  omega
theorem indexAll (hb : 2 ≤ b) (hm : 2 ≤ m) (a : Row b m) :
    rowAt hm (rowOut (machine hb hm) a) ((machine hb hm).out a.1 a.2) = a := by
  let j := rowOut (machine hb hm) a
  let u := (machine hb hm).out a.1 a.2
  have e : number (rowAt hm j u) = number a := (numberAt hm j u).trans (Nat.div_add_mod (number a) b)
  exact radixUnique _ _ _ _ e

theorem indexUnique (hb : 2 ≤ b) (hm : 2 ≤ m) (i j : Fin m) (u v : Fin b)
    (h : rowAt hm i u = rowAt hm j v) : i=j ∧ u=v := by
  constructor
  · exact (stepAt hb hm i u).symm.trans (by rw [h,stepAt])
  · exact (digitAt hb hm i u).symm.trans (by rw [h,digitAt])

theorem mulSame (cop : Nat.gcd b m=1)
    (s : Fin m) (x y : Fin b) (a : Peak (s,x)) (d : Peak (s,y)) : x=y := by
  have h := Nat.div_add_mod (m*x.val+s.val) b
  have t := Nat.div_add_mod (m*y.val+s.val) b
  change (m*x.val+s.val)%b=b-1 at a
  change (m*y.val+s.val)%b=b-1 at d
  rw [a] at h;rw [d] at t
  have diff (i j : Fin b) (ij : j.val ≤ i.val)
      (p : b*((m*i.val+s.val)/b)+(b-1)=m*i.val+s.val)
      (q : b*((m*j.val+s.val)/b)+(b-1)=m*j.val+s.val) : i=j := by
    have v : b ∣ m*(i.val-j.val) := by
      refine ⟨(m*i.val+s.val)/b-(m*j.val+s.val)/b,?_⟩
      rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib];omega
    have u := cancel cop _ v
    by_cases z : i.val-j.val=0
    · omega
    have := Nat.le_of_dvd (by omega : 0<i.val-j.val) u;omega
  rcases Nat.le_total x.val y.val with e|e
  · exact (diff y x e t h).symm
  · exact diff x y e h t

theorem stableDigit (hb : 2 ≤ b) (hm : 2 ≤ m) (a : Row b m) (s : Fin m) (eq : a.1.val=0)
    (u : Peak a) (ne : s ≠ a.1) :
    (machine hb hm).step s a.2 ≠ (machine hb hm).step a.1 a.2 := by
  have z := threshold hb hm a.2 a.1 u s (by omega)
  intro h;rw [h] at z;exact (Nat.lt_irrefl _ z)
#print axioms indexAll
#print axioms indexUnique
