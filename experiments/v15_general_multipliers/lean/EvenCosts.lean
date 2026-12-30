import EvenWeights
namespace Rigid.EvenStrip
open Kind

def C (b d : Nat) := A b 1 :: A b 2 :: A b 3 ::
    (List.range (d-3)).map (fun i => A b (i+4))
def D (b d : Nat) := B b 1 :: (List.range (d-4)).map (fun i => B b (i+4))

def sumC (m d : Nat) (k : Kind) :=
  wa m 1 k + wa m 2 k + wa m 3 k + ((d:Int)-3)*wa m 4 k
def sumD (m d : Nat) (k : Kind) :=
  wb m 1 k + ((d:Int)-4)*wb m 4 k

theorem constSum (w : Nat → Int) (f : Nat → Nat) (n : Nat) (z : Int)
    (h : ∀ i, i < n → w (f i) = z) :
    isum w ((List.range n).map f) = (n:Int)*z := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [List.range_succ,List.map_append,append,ih (fun _ hi => h _ (by omega)),
      List.map_cons,List.map_nil,isum,isum,h _ (by omega),Int.ofNat_add,Int.add_mul]
    simp

theorem costC {b d : Nat} (hb : b%2=0) (lo : 5 ≤ d) (hi : 2*d ≤ b) (r m : Nat) :
    isum (rate b m r) (C b d) = sumC m d (family r) := by
  unfold C sumC
  rw [isum,isum,isum,wa_ok hb (by omega),wa_ok hb (by omega),wa_ok hb (by omega)]
  rw [constSum _ _ _ (wa m 4 (family r)) (by
    intro i hi
    rw [wa_ok hb (by omega)]
    cases family r <;> simp [wa,show i+4≠1 by omega,show i+4≠2 by omega,
      show i+4≠3 by omega,show ¬i+4≤3 by omega]),Int.ofNat_sub (by omega)]
  rw [show ((3:Nat):Int)=3 by rfl]
  omega

theorem costD {b d : Nat} (hb : b%2=0) (lo : 5 ≤ d) (hi : 2*d ≤ b) (r m : Nat) :
    isum (rate b m r) (D b d) = sumD m d (family r) := by
  unfold D sumD
  rw [isum,wb_ok hb (by omega)]
  rw [constSum _ _ _ (wb m 4 (family r)) (by
    intro i hi
    rw [wb_ok hb (by omega)]
    cases family r <;> simp [wb,show i+4≠1 by omega]),Int.ofNat_sub (by omega)]
  rfl

theorem squares {m d : Nat} (h : 5 ≤ d ∧ d < m) :
    (25:Int) ≤ (d:Int)*d ∧ (d:Int)*d ≤ (m:Int)*m ∧ (d:Int)*m ≤ (m:Int)*m := by
  have h1 := Int.mul_le_mul_of_nonneg_right (show (5:Int) ≤ d by omega) (Int.ofNat_nonneg d)
  have h2 := Int.mul_le_mul_of_nonneg_left (show (d:Int) ≤ m by omega) (Int.ofNat_nonneg d)
  have h3 := Int.mul_le_mul_of_nonneg_right (show (d:Int) ≤ m by omega) (Int.ofNat_nonneg m)
  omega

theorem quadratic {u d : Nat} (ne : u ≠ d) : (d:Int)*d-2*(d:Int)*d <
    (u:Int)*u-2*(u:Int)*d := square _ _ (by omega)

theorem split {x y : Int} (z : Int) :
    (x-z)*(2*y) = 2*y*x-z*(2*y) := by
  rw [Int.sub_mul,Int.mul_comm x]

theorem up_win {m d : Nat} (h : 5 ≤ d ∧ d < m) (hm : 10 ≤ m) (k : Kind)
    (hk : Ok m k) (ne : k ≠ up d) : sumC m d (up d) < sumC m d k := by
  have sq := squares h
  have sz := sizes hm
  let x : Int := d
  have own : sumC m d (up d) = T m - (x-1)*P m + 22 - x*x := by
    simp [sumC,wa,va,ca]
    rw [Int.mul_add,split,Int.sub_mul,Int.sub_mul x 1,Int.mul_assoc 2]
    unfold x
    omega
  rw [own]
  have sm : T m - (x-1)*P m + 22 - x*x < T m - (x-1)*P m := by unfold x; omega
  have z : T m - (x-1)*P m < 0 := by
    have := Int.mul_le_mul_of_nonneg_right (show (2:Int) ≤ x-1 by unfold x; omega)
      (show 0 ≤ P m by unfold P; omega)
    unfold T P at *
    omega
  cases k with
  | pos =>
    simp [sumC,wa]
    rw [Int.sub_mul,Int.sub_mul]
    unfold x
    omega
  | seven =>
    simp [sumC,wa,H]
    rw [Int.mul_add,split,Int.sub_mul,Int.sub_mul,Int.mul_assoc 2 (m:Int) (d:Int),Int.mul_comm (m:Int) (d:Int)]
    unfold T K x at *
    simp only [Int.mul_assoc] at *
    omega
  | up u =>
    have n : u ≠ d := fun e => ne (e ▸ rfl)
    have q := quadratic n
    simp [sumC,wa,va,ca]
    rw [Int.mul_add,split,Int.sub_mul,Int.sub_mul]
    unfold x
    rw [Int.mul_assoc 2 (d:Int)] at q
    omega
  | neg =>
    have := Int.mul_nonneg (show 0 ≤ (d:Int)-3 by omega) (show 0 ≤ K m by omega)
    simp [sumC,wa]; omega
  | core => simp [sumC,wa]; omega
  | down u =>
    have hcb := (dn_size (show 5 ≤ u ∧ u < m from hk) hm).1
    have := Int.mul_nonneg (show 0 ≤ (d:Int)-3 by omega) (show 0 ≤ cb m u by omega)
    simp [sumC,wa]; omega

theorem dn_win {m d : Nat} (h : 5 ≤ d ∧ d < m) (hm : 10 ≤ m) (k : Kind)
    (hk : Ok m k) (ne : k ≠ down d) : sumD m d (down d) < sumD m d k := by
  have sq := squares h
  have sz := sizes hm
  let x : Int := d
  have own : sumD m d (down d) = 3*(m:Int)*m - (x-4)*(K m - 2*m) - x*x := by
    simp [sumD,wb,vb,cb]
    rw [Int.mul_add (↑d-4) (K m - 2*m),split,Int.mul_assoc 2]
    unfold x
    omega
  rw [own]
  have sm : 3*(m:Int)*m - (x-4)*(K m - 2*m) - x*x < K m - (x-4)*K m := by
    rw [Int.mul_sub,split,Int.mul_assoc 2 (m:Int) x,Int.mul_comm (m:Int) x]
    unfold K x
    rw [Int.mul_assoc 3,Int.mul_assoc 10]
    omega
  have z : K m - (x-4)*K m ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ x-4 by unfold x; omega)
      (show 0 ≤ K m by omega)
    omega
  cases k with
  | neg => simpa [sumD,wb,Int.sub_eq_add_neg,x] using sm
  | seven =>
    have := Int.mul_nonneg (show 0 ≤ (d:Int)-4 by omega) (show 0 ≤ H m by unfold H P; omega)
    have := show 0 ≤ H m by unfold H P; omega
    simp [sumD,wb]; omega
  | down u =>
    have n : u ≠ d := fun e => ne (e ▸ rfl)
    have q := quadratic n
    simp [sumD,wb,vb,cb]
    rw [Int.mul_add (↑d-4) (K m-2*m),split]
    unfold x
    rw [Int.mul_assoc 2 (d:Int)] at q
    omega
  | pos =>
    have := Int.mul_nonneg (show 0 ≤ (d:Int)-4 by omega) (show 0 ≤ P m by unfold P; omega)
    have := show 0 ≤ P m by unfold P; omega
    simp [sumD,wb]; omega
  | core => simp [sumD,wb]; omega
  | up u =>
    have hca := (up_size (show 5 ≤ u ∧ u < m from hk)).1
    have := Int.mul_nonneg (show 0 ≤ (d:Int)-4 by omega) (show 0 ≤ ca m u by unfold P at hca;omega)
    have := show 0 ≤ ca m u by unfold P at hca;omega
    simp [sumD,wb]; omega

end Rigid.EvenStrip
