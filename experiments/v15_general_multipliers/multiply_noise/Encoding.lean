import Exists

namespace Multiply

/-- Write exactly d base-b digits, least significant first. -/
def digits (b d : Nat) (hb : 2 ≤ b) (x : Fin (b^d)) : List (Fin b) :=
  match d with
  | 0 => []
  | n+1 =>
    ⟨x.val % b,Nat.mod_lt _ (by omega)⟩ ::
      digits b n hb ⟨x.val / b,(Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
        (by rw [← Nat.pow_succ];exact x.isLt)⟩

/-- Read the first d digits, padding a shorter word on the high end with zeroes. -/
def pack (b d : Nat) (hb : 2 ≤ b) (xs : List (Fin b)) : Fin (b^d) :=
  match d, xs with
  | 0, _ => ⟨0,by simp⟩
  | n+1, [] => ⟨0,Nat.pow_pos (by omega)⟩
  | n+1, x :: t =>
    let y := pack b n hb t
    ⟨x.val + b*y.val,by
      have h := Nat.mul_le_mul_left b y.isLt
      change b*(y.val+1) ≤ b*b^n at h
      rw [Nat.mul_succ] at h
      rw [Nat.pow_succ']
      omega⟩

theorem digitsLength (b d : Nat) (hb : 2 ≤ b) (x : Fin (b^d)) :
    (digits b d hb x).length=d := by
  induction d with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

theorem unpack (b d : Nat) (hb : 2 ≤ b) (xs : List (Fin b)) (l : xs.length=d) :
    digits b d hb (pack b d hb xs)=xs := by
  induction d generalizing xs with
  | zero =>
    have e := List.length_eq_zero.mp l
    subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp at l
    | cons x xs =>
      rw [digits,pack]
      rw [List.length_cons,Nat.succ.injEq] at l
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.isLt,
        Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt x.isLt,Nat.zero_add]
      rw [ih _ l]

theorem packDigits (b d : Nat) (hb : 2 ≤ b) (x : Fin (b^d)) :
    pack b d hb (digits b d hb x) = x := by
  induction d with
  | zero =>
    have u := x.isLt
    change x.val < 1 at u
    apply Fin.ext
    change 0 = x.val
    omega
  | succ n ih =>
    rw [digits,pack]
    dsimp only
    apply Fin.ext;dsimp only
    rw [ih]
    exact Nat.mod_add_div _ _

variable {b m d : Nat}
private theorem blockAccounting (hb : 2 ≤ b) (hm : 2 ≤ m) (c : Fin m) (x : Fin (b^d)) :
    (pack b d hb (run (machine hb hm) c (digits b d hb x))).val +
      b^d * (endAt (machine hb hm) c (digits b d hb x)).val = m*x.val + c.val := by
  induction d generalizing c with
  | zero =>
    have u := x.isLt
    change x.val < 1 at u
    have q : x.val=0 := by omega
    change 0+b^0*c.val=m*x.val+c.val
    simp [q]
  | succ n ih =>
    let M := machine hb hm
    let a : Fin b := ⟨x.val%b,Nat.mod_lt _ (by omega)⟩
    let y : Fin (b^n) := ⟨x.val/b,(Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
      (by rw [← Nat.pow_succ];exact x.isLt)⟩
    let t := M.step c a
    let w := digits b n hb y
    let z := pack b n hb (run M t w)
    let v := endAt M t w
    have step : (M.out c a).val + b*t.val = m*a.val+c.val := Nat.mod_add_div _ _
    have rest : z.val + b^n*v.val = m*y.val + t.val := ih t y
    have val : a.val + b*y.val = x.val := Nat.mod_add_div _ _
    rw [digits,run,endAt,pack]
    change (M.out c a).val + b*z.val + b^(n+1)*v.val = m*x.val + c.val
    have pw := congrArg (fun z => z*v.val) (Nat.pow_succ' (m:=b) (n:=n))
    dsimp only at pw
    rw [pw,Nat.mul_assoc b (b^n) v.val,Nat.add_assoc,←Nat.mul_add,rest]
    have u := congrArg (m*·) val
    change m*(a.val+b*y.val)=m*x.val at u
    rw [Nat.mul_add,Nat.mul_left_comm m b] at u
    rw [Nat.mul_add b (m*y.val)]
    omega

theorem trueDigit (hb : 2 ≤ b) (hm : 2 ≤ m) (hB : 2 ≤ b^d) (c : Fin m) (x : Fin (b^d)) :
    pack b d hb (run (machine hb hm) c (digits b d hb x)) = (machine hB hm).out c x ∧
    endAt (machine hb hm) c (digits b d hb x) = (machine hB hm).step c x := by
  have a := blockAccounting hb hm c x
  let q := pack b d hb (run (machine hb hm) c (digits b d hb x))
  let t := endAt (machine hb hm) c (digits b d hb x)
  change q.val + b^d*t.val = m*x.val+c.val at a
  constructor
  · apply Fin.ext
    change q.val = (m*x.val+c.val) % b^d
    rw [← a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q.isLt]
  · apply Fin.ext
    change t.val = (m*x.val+c.val) / b^d
    rw [← a,Nat.add_mul_div_left _ _ (by omega : 0 < b^d),Nat.div_eq_of_lt q.isLt,Nat.zero_add]
#print axioms trueDigit
#print axioms unpack
#print axioms packDigits
end Multiply
