import Exists
namespace Multiply
variable {b m : Nat}

/-- The n-digit transition is division by b^n after adding the old carry.
    The word is read from the least significant digit. -/
theorem wideDigits (hb : 2 ≤ b) (hm : 2 ≤ m) (n : Nat) (s : Fin m) (x : Nat)
    (bound : x < b^n) :
    ∃ w : List (Fin b), w.length = n ∧
      (endAt (machine hb hm) s w).val = (m*x+s.val) / b^n := by
  induction n generalizing s x with
  | zero =>
    rw [Nat.pow_zero] at bound
    have e : x=0 := by omega
    exact ⟨[],rfl,by simp [endAt,e]⟩
  | succ n ih =>
    have pos : 0<b := by omega
    let d : Fin b := ⟨x%b,Nat.mod_lt _ pos⟩
    have small : x/b < b^n := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.pow_succ] at bound)
    obtain ⟨w,l,h⟩ := ih ((machine hb hm).step s d) (x/b) small
    refine ⟨d::w,by simp [l],?_⟩
    rw [endAt,h,Nat.pow_succ',←Nat.div_div_eq_div_mul]
    have splitX : m*x+s.val = m*(x%b)+s.val + b*(m*(x/b)) := by
      have u := congrArg (m*·) (Nat.div_add_mod x b)
      dsimp only at u
      rw [Nat.mul_add,Nat.mul_left_comm m b (x/b)] at u
      omega
    rw [splitX,Nat.add_mul_div_left _ _ pos,Nat.add_comm (_/b)]
    rfl

theorem wideReachAt (hb : 2 ≤ b) (hm : 2 ≤ m) (n : Nat) (big : m ≤ b^n) (s c : Fin m) :
    ∃ w : List (Fin b), w.length=n ∧ endAt (machine hb hm) s w=c := by
  let B := b^n
  let x := (c.val*B+(m-1)-s.val)/m
  have h := Nat.div_add_mod (c.val*B+(m-1)-s.val) m
  have t := Nat.mod_lt (c.val*B+(m-1)-s.val) (by omega : 0<m)
  change m ≤ B at big
  have lo : c.val*B ≤ m*x+s.val := by unfold x;omega
  have hi : m*x+s.val < (c.val+1)*B := by rw [Nat.succ_mul];unfold x;omega
  have xb : x < B := by
    have l := Nat.mul_le_mul_right B c.isLt
    apply Nat.lt_of_not_ge;intro p
    have q := Nat.mul_le_mul_left m p
    change m*B ≤ m*x at q
    change (c.val+1)*B ≤ m*B at l
    omega
  obtain ⟨w,l,e⟩ := wideDigits hb hm n s x xb
  exact ⟨w,l,Fin.ext (e.trans (Nat.div_eq_of_lt_le lo hi))⟩

theorem widePow (hb : 2 ≤ b) (n : Nat) : n < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left (b^n) hb
    rw [Nat.pow_succ]
    omega
theorem wideReach (hb : 2 ≤ b) (hm : 2 ≤ m) (s c : Fin m) :
    ∃ w, endAt (machine hb hm) s w = c := by
  obtain ⟨w,_,e⟩ := wideReachAt hb hm m (Nat.le_of_lt (widePow hb m)) s c
  exact ⟨w,e⟩

private theorem wideClose (hb : 2 ≤ b) (hm : 2 ≤ m) (w : List (Fin b))
    (s t : Fin m) (a : s.val < t.val+b^w.length) (d : t.val < s.val+b^w.length)
    (h : run (machine hb hm) s w = run (machine hb hm) t w) : s=t := by
  induction w generalizing s t with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero] at a d
    omega
  | cons x w ih =>
    rw [run,run] at h
    obtain ⟨e,r⟩ := List.cons.inj h
    have eq := congrArg Fin.val e
    change (m*x.val+s.val)%b=(m*x.val+t.val)%b at eq
    have u := Nat.div_add_mod (m*x.val+s.val) b
    have v := Nat.div_add_mod (m*x.val+t.val) b
    rw [eq] at u
    rw [List.length_cons,Nat.pow_succ'] at a d
    have low (y z B : Nat) (q : b*y < b*z+b*B) : y < z+B := by
      apply Nat.lt_of_not_ge; intro l
      have le := Nat.mul_le_mul_left b l
      rw [Nat.mul_add] at le;omega
    have same := ih _ _ (low _ _ _ (by
      change b*((m*x.val+s.val)/b) < b*((m*x.val+t.val)/b)+b*b^w.length;omega))
      (low _ _ _ (by
        change b*((m*x.val+t.val)/b) < b*((m*x.val+s.val)/b)+b*b^w.length;omega)) r
    have q := congrArg Fin.val same
    change (m*x.val+s.val)/b=(m*x.val+t.val)/b at q
    rw [q] at u;omega

theorem wideSeparate (hb : 2 ≤ b) (hm : 2 ≤ m) (w : List (Fin b)) (big : m ≤ b^w.length)
    (s t : Fin m) (h : run (machine hb hm) s w = run (machine hb hm) t w) : s=t :=
  wideClose hb hm w s t (by omega) (by omega) h

theorem wideAfter {M N : Machine b m} {s t : Fin m} (h : alike M N s t)
    (w : List (Fin b)) : alike M N (endAt M s w) (endAt N t w) := by
  induction w generalizing s t with
  | nil => exact h
  | cons x _w ih =>
    apply ih
    intro u
    have e := h (x::u)
    rw [run,run] at e
    exact (List.cons.inj e).2

theorem wideLift (hb : 2 ≤ b) (hm : 2 ≤ m) (N : Machine b m)
    (s t : Fin m) (e : alike (machine hb hm) N s t) (v : Fin m) :
    ∃ c, alike (machine hb hm) N c v := by
  let M := machine hb hm
  have each (c) : ∃ i, alike M N c i := by
    obtain ⟨w,q⟩ := wideReach hb hm s c
    exact ⟨endAt N t w,by rw [←q];exact wideAfter e w⟩
  let f := fun c => Classical.choose (each c)
  have good (c) : alike M N c (f c) := Classical.choose_spec (each c)
  have inj (c d) (h : f c = f d) : c=d := by
    let w := List.replicate m (⟨0,by omega⟩ : Fin b)
    have z := good c w
    rw [h,good d w] at z
    apply wideSeparate hb hm w _ c d z.symm
    simpa [w] using (Nat.le_of_lt (widePow hb m))
  obtain ⟨c,rfl⟩ := full f inj v
  exact ⟨c,good c⟩
#print axioms wideReach
#print axioms wideSeparate
#print axioms wideLift
end Multiply
