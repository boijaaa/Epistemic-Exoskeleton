import Grouping
import Optimal
import WideLower
namespace Multiply
variable {b m d k : Nat}

theorem powCoprime (cop : Nat.gcd b m=1) (d : Nat) : Nat.gcd (b^d) m = 1 := by
  rw [Nat.gcd_comm] at cop ⊢
  induction d with
  | zero => simp
  | succ d ih =>
    have h := Nat.gcd_mul_dvd_mul_gcd m (b^d) b
    rw [ih,cop,Nat.one_mul,Nat.dvd_one] at h
    rwa [Nat.pow_succ]

theorem trueGrouped (hb : 2 ≤ b) (hm : 2 ≤ m) (hB : 2 ≤ b^d) :
    grouped hb d (machine hb hm) = machine hB hm := by
  apply eqM
  · funext c x;exact (trueDigit hb hm hB c x).1
  · funext c x;exact (trueDigit hb hm hB c x).2

/-- A robust example for a machine consuming blocks of d digits expands
    to a robust example at the original radix with the same error budget. -/
theorem transfer (hb : 2 ≤ b) (hd : 1 ≤ d) (M : Machine b m)
    (s : Fin m) (w : List (Fin (b^d))) (h : robust (grouped hb d M) s w k) :
    robust M s (ungroup hb d w) k := by
  intro y l a N u
  let z := ungroup hb d w
  have v := triangle (run N s z) (run M s z) y (by rw [len,l]) (by rw [len,l])
  have near : gap M N s s z ≤ 2*k := by unfold gap;unfold z at v ⊢;omega
  have small := Nat.le_trans (blockGap hb M N s s w) near
  obtain ⟨t,e,p,q⟩ := mid (run (grouped hb d N) s w) (run (grouped hb d M) s w) k
    (by rw [len,len]) small
  exact ungroupAlike hb hd M N s s (h t (e.trans (len _ _ _)) q _ p)

/-- General quantitative bounds. No one-digit hypothesis is imposed on m.
    One may take d to be the number of digits of m in radix b. -/
theorem wideBounds (hb : 2 ≤ b) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) (hd : 1 ≤ d) (big : m < b^d) :
    (∃ w : List (Fin b), w.length=(2*k+1)*(b^d)*m*d ∧ robust (machine hb hm) ⟨0,by omega⟩ w k) ∧
    (∀ w, robust (machine hb hm) ⟨0,by omega⟩ w k → (2*k+1)*b*m ≤ w.length) := by
  have hB : 2 ≤ b^d := by omega
  obtain ⟨w,l,h⟩ := (exactCoprime _ m k hB hm big (powCoprime cop d) hk).1
  rw [← trueGrouped hb hm hB] at h
  exact ⟨⟨ungroup hb d w,by rw [ungroupLen,l],transfer hb hd _ _ _ h⟩,
         fun w => wideLower hb hm w k⟩
#print axioms transfer
#print axioms wideBounds
end Multiply
