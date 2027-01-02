import Exists
namespace Multiply
variable {b m : Nat}

/-- Every carry, including a multi-digit carry, admits a digit with maximal output. -/
theorem wideDigit (hb : 2 ≤ b) (cop : Nat.gcd b m = 1) (c : Fin m) :
    ∃ x : Fin b, (m*x.val+c.val)%b = b-1 := by
  let f : Fin b → Fin b := fun x => ⟨(m*x.val)%b,Nat.mod_lt _ (by omega)⟩
  have inj (x y) (h : f x = f y) : x = y := by
    have e := congrArg Fin.val h
    rcases Nat.le_total x.val y.val with h|h
    · exact nodiff hb cop x y h e
    · exact (nodiff hb cop y x h e.symm).symm
  have cm := Nat.mod_lt c.val (by omega : 0 < b)
  obtain ⟨x,q⟩ := full f inj ⟨b-1-c.val%b,by omega⟩
  have e : (m*x.val)%b=b-1-c.val%b := congrArg Fin.val q
  refine ⟨x,?_⟩
  rw [Nat.add_mod,e,Nat.mod_eq_of_lt (by omega)];omega

/-- A common input contracts carry differences. Identical output digits
    imply exact division of the difference by the base. -/
theorem stepShrink (hb : 2 ≤ b) (hm : 2 ≤ m) (x : Fin b) (s t : Fin m)
    (st : s < t) :
    let M := machine hb hm
    let d := (M.step t x).val - (M.step s x).val
    d ≤ t.val - s.val ∧ (M.out t x = M.out s x → b*d=t.val-s.val) := by
  dsimp only [machine]
  have p := Nat.div_add_mod (m*x.val+s.val) b
  have q := Nat.div_add_mod (m*x.val+t.val) b
  have u := Nat.mod_lt (m*x.val+s.val) (by omega : 0 < b)
  constructor
  · apply Nat.le_of_not_gt;intro hi
    have h := Nat.mul_le_mul_left b hi
    rw [Nat.mul_succ,Nat.mul_sub_left_distrib b ((m*x.val+t.val)/b)] at h
    have g := Nat.mul_le_mul_right (t.val-s.val) hb
    omega
  · intro h
    have eq := congrArg Fin.val h
    dsimp only at eq
    rw [Nat.mul_sub_left_distrib]
    omega

/-- The same word works for all larger starting carries and all continuations.
    At most d of its L output digits can agree if the initial gap is at most b^d. -/
theorem wideFrontBound (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1)
    (s : Fin m) (L : Nat) :
    ∃ w : List (Fin b), w.length=L ∧ ∀ v : List (Fin b), ∀ t : Fin m,
    s < t → ∀ d : Nat, t.val - s.val ≤ b^d →
    L ≤ distance (run (machine hb hm) t (w++v)) (run (machine hb hm) s (w++v)) + d := by
  let M := machine hb hm
  induction L generalizing s with
  | zero => exact ⟨[],rfl,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨x,eq⟩ := wideDigit hb cop s
    obtain ⟨w,len,h⟩ := ih (M.step s x)
    refine ⟨x::w,by simp [len],?_⟩
    intro v t st d l
    have lt : M.step s x < M.step t x := threshold hb hm x s eq t st
    obtain ⟨dec,div⟩ := stepShrink hb hm x s t st
    have recu := h v (M.step t x) lt
    rw [List.cons_append,run,run.eq_2 _ s x,distance]
    split
    · rename_i e
      have u := div e
      change b*((M.step t x).val - (M.step s x).val)=_ at u
      cases d with
      | zero =>
        rw [Nat.pow_zero] at l
        have q := Nat.mul_le_mul_right ((M.step t x).val - (M.step s x).val) hb
        omega
      | succ d =>
        rw [Nat.pow_succ,Nat.mul_comm] at l
        have q := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq u) l) (by omega : 0 < b)
        have a := recu d q
        unfold M at a
        omega
    · have a := recu d (Nat.le_trans dec l)
      unfold M at a
      omega

theorem wideFront (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1) (n : Nat) :
    ∃ w : List (Fin b), ∀ v : List (Fin b), ∀ c : Fin m, c.val ≠ 0 →
    n ≤ distance (run (machine hb hm) c (w++v)) (run (machine hb hm) ⟨0,by omega⟩ (w++v)) := by
  have pow (d : Nat) : d < b^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.pow_succ]
      have := Nat.mul_le_mul_left (b^d) hb
      omega
  let z : Fin m := ⟨0,by omega⟩
  obtain ⟨w,_,h⟩ := wideFrontBound hb hm cop z (n+m)
  refine ⟨w,fun v c ne => ?_⟩
  have eq : z.val=0 := rfl
  have a := h v c (by omega) m (by have := pow m;omega)
  exact Nat.le_of_add_le_add_right a
#print axioms wideFrontBound
#print axioms wideFront
end Multiply
