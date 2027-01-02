import WideFront
namespace Multiply
variable {b m : Nat}

/-- A threshold prefix with the sharp carry-gap allowance. -/
theorem thresholdWindow (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1)
    (s : Fin m) (L : Nat) :
    ∃ w : List (Fin b), w.length=L ∧ ∀ t : Fin m,
    s < t → ∀ d : Nat, t.val - s.val < b^(d+1) →
    L ≤ distance (run (machine hb hm) t w) (run (machine hb hm) s w) + d := by
  let M := machine hb hm
  induction L generalizing s with
  | zero => exact ⟨[],rfl,fun _ _ _ _ => Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨x,eq⟩ := wideDigit hb cop s
    obtain ⟨w,len,h⟩ := ih (M.step s x)
    refine ⟨x::w,by simp [len],?_⟩
    intro t st d l
    have lt : M.step s x < M.step t x := threshold hb hm x s eq t st
    obtain ⟨dec,div⟩ := stepShrink hb hm x s t st
    have recu := h (M.step t x) lt
    rw [run,run.eq_2 _ s x,distance]
    split
    · rename_i e
      have u := div e
      change b*((M.step t x).val - (M.step s x).val)=_ at u
      rw [Nat.pow_succ,Nat.mul_comm] at l
      have q := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_of_eq u) l)
      cases d with
      | zero => rw [Nat.pow_zero] at q;omega
      | succ d =>
        have a := recu d q
        unfold M at a
        omega
    · have a := recu d (Nat.lt_of_le_of_lt dec l)
      unfold M at a
      omega

/-- Carries that differ by b^d agree for the first d output digits regardless
    of the input. This bound allows words shorter than d as well. -/
theorem hiddenDigits (hb : 2 ≤ b) (hm : 2 ≤ m) (s t : Fin m) (d : Nat)
    (h : t.val=s.val+b^d) (w : List (Fin b)) :
    distance (run (machine hb hm) t w) (run (machine hb hm) s w) ≤ w.length-d := by
  let M := machine hb hm
  induction w generalizing s t d with
  | nil => exact Nat.zero_le _
  | cons x w ih =>
    rw [run,run.eq_2 _ s x,distance,List.length_cons]
    have trivial (i j : Fin m) :
        distance (run M j w) (run M i w) ≤ w.length := by
      clear ih
      induction w generalizing i j with
      | nil => exact Nat.zero_le _
      | cons a l q =>
        rw [run,run.eq_2 _ i a,distance,List.length_cons]
        have := q (M.step i a) (M.step j a)
        split <;> omega
    cases d with
    | zero =>
      have := trivial (M.step s x) (M.step t x)
      unfold M at this
      split <;> omega
    | succ d =>
      have eq : m*x.val+t.val=m*x.val+s.val+b*b^d := by
        rw [h,Nat.pow_succ,Nat.mul_comm (b^d),Nat.add_assoc]
      have out : M.out t x=M.out s x := by
        apply Fin.ext
        change (m*x.val+t.val)%b=(m*x.val+s.val)%b
        rw [eq,Nat.add_mul_mod_self_left]
      have step : (M.step t x).val=(M.step s x).val+b^d := by
        change (m*x.val+t.val)/b=(m*x.val+s.val)/b+b^d
        rw [eq,Nat.add_mul_div_left _ _ (by omega : 0<b)]
      unfold M at out step
      rw [if_pos out,Nat.add_zero,Nat.succ_sub_succ_eq_sub]
      exact ih _ _ d step

def frontSeparation (hb : 2 ≤ b) (hm : 2 ≤ m) (n : Nat) (w : List (Fin b)) :=
  ∀ t : Fin m, t.val ≠ 0 →
    n ≤ distance (run (machine hb hm) t w) (run (machine hb hm) ⟨0,by omega⟩ w)

/-- Separation of initial carry 0 from all nonzero carries in the true
    multiplication machine, not identification among arbitrary machines. -/
theorem frontSharp (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1)
    (n d L : Nat) (hn : 1 ≤ n) (lo : b^d < m) (hi : m ≤ b^(d+1)) :
    (∃ w : List (Fin b), w.length = L ∧ frontSeparation hb hm n w) ↔ n+d ≤ L := by
  let z : Fin m := ⟨0,by omega⟩
  have hz : z.val=0 := rfl
  constructor
  · rintro ⟨w,l,h⟩
    let t : Fin m := ⟨b^d,lo⟩
    have ht : t.val=b^d := rfl
    have a := h t (by rw [ht]; exact Nat.ne_of_gt (Nat.pow_pos (by omega)))
    have q := Nat.le_trans a (hiddenDigits hb hm z t d (by rw [hz,ht,Nat.zero_add]) w)
    omega
  · intro v
    obtain ⟨w,l,h⟩ := thresholdWindow hb hm cop z L
    refine ⟨w,l,fun t ne => ?_⟩
    have q := h t (by omega) d (by omega)
    exact Nat.le_of_add_le_add_right (Nat.le_trans v q)
#print axioms frontSharp
end Multiply
