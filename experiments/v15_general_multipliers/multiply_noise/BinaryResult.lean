import No18
import Nineteen
import Seed2
import Seed3
namespace Multiply.Binary

def minimum (k : Nat) : Nat := if k=1 then 19 else (2*k+1)*6

def exampleWord (k : Nat) : W :=
  if k ≤ 1 then w19
  else if k%2=0 then word X2 A2 Y2 B2 ((k-2)/2)
  else word X3 A3 Y3 B3 ((k-3)/2)

theorem lenCopies (X : W) (n : Nat) : (copies X n).length=n*X.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem evenLen (n : Nat) : (word X2 A2 Y2 B2 n).length=(2*(2+2*n)+1)*6 := by
  simp only [word,List.length_append,lenCopies]
  change n*4+(30+(n*20+0))=_
  omega
theorem oddLen (n : Nat) : (word X3 A3 Y3 B3 n).length=(2*(3+2*n)+1)*6 := by
  simp only [word,List.length_append,lenCopies]
  change n*4+(15+(n*20+27))=_
  omega

/-- The example is given explicitly for every positive error budget. -/
theorem sharp (k : Nat) (hk : 1 ≤ k) :
    (exampleWord k).length=minimum k ∧ robust T 0 (exampleWord k) k ∧
    ∀ w, robust T 0 w k → minimum k ≤ w.length := by
  have low (w : W) (h : robust T 0 w k) : minimum k ≤ w.length := by
    have l := wideLower (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) w k h
    unfold minimum
    split
    · rename_i he;subst k
      have ne : w.length ≠ 18 := fun e => no18 w e h
      omega
    · omega
  refine ⟨?_,?_,low⟩
  · unfold exampleWord minimum
    split
    · rw [if_pos (by omega)];rfl
    rw [if_neg (show k ≠ 1 by omega)]
    split
    · rw [evenLen];omega
    · rw [oddLen];omega
  · unfold exampleWord
    split
    · rw [show k=1 by omega];exact good19
    split
    · have q := good2 ((k-2)/2)
      rw [show 2+2*((k-2)/2)=k by omega] at q
      exact q
    · have q := good3 ((k-3)/2)
      rw [show 3+2*((k-3)/2)=k by omega] at q
      exact q
#print axioms sharp

theorem attainable (k n : Nat) (hk : 1 ≤ k) :
    (∃ w : W, w.length=n ∧ robust T 0 w k) ↔ minimum k ≤ n := by
  obtain ⟨l,h,q⟩ := sharp k hk
  constructor
  · rintro ⟨w,rfl,r⟩; exact q w r
  intro b
  let w := exampleWord k
  let v := List.replicate (n-minimum k) (0 : Fin 2)
  refine ⟨w++v, by simp [w,v,l]; omega, ?_⟩
  intro y ly sy N d
  have a := triangle (run N 0 (w++v)) (run T 0 (w++v)) y (by rw [len,ly]) (by rw [len,ly])
  have near : gap T N 0 0 (w++v) ≤ 2*k := by unfold gap;omega
  rw [gap_append] at near
  obtain ⟨z,u,f,g⟩ := mid (run N 0 w) (run T 0 w) k (by rw [len,len])
    (Nat.le_trans (Nat.le_add_right _ _) near)
  exact h z (u.trans (len N w 0)) g N f
#print axioms attainable
end Multiply.Binary
