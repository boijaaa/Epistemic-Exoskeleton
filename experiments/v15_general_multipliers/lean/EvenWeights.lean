import RigidLex
import RigidEven
namespace Rigid.EvenStrip

/-! Outer rows of the even-base construction, for unbounded m.
A i denotes the i-th odd position from the right, B i the i-th
positive even position from the right. The columns 1, 2 and 3 in
this numbering need special costs. -/
def A (b i : Nat) := b+1-2*i
def B (b i : Nat) := b-2*i

inductive Kind where
| pos | neg | seven | core | up (u : Nat) | down (u : Nat)
open Kind

def family (r : Nat) : Kind :=
  if r < 10 then
    if r = 0 ∨ r = 1 ∨ r = 8 then pos
    else if r = 2 ∨ r = 6 then neg
    else if r = 7 then seven else core
  else if r%2=0 then up (r/2) else down (r/2)

def Ok (m : Nat) : Kind → Prop
  | up u | down u => 5 ≤ u ∧ u < m
  | _ => True

def K (m : Nat) : Int := 10 * m * m
def P (m : Nat) : Int := 10 * K m
def T (m : Nat) : Int := 4 * K m
def H (m : Nat) : Int := P m + 2*m

def va (m u : Nat) : Int := T m + (u:Int)*u - 6*u + 20
def ca (m u : Nat) : Int := P m + 2*u
def vb (m u : Nat) : Int := 3*(m:Int)*m + (u:Int)*u - 8*u
def cb (m u : Nat) : Int := K m - 2*m + 2*u

def wa (m : Nat) (i : Nat) : Kind → Int
  | pos => if i=1 then T m else -P m
  | neg => K m
  | core => 0
  | seven => if i=1 then 0 else if i=2 then T m - P m + 2*m + 1 else
        if i=3 then T m - P m else -H m
  | up u => if i=1 then va m u else if i≤3 then -P m+1 else -ca m u
  | down u => cb m u

def wb (m : Nat) (i : Nat) : Kind → Int
  | pos => P m
  | neg => if i=1 then K m else -K m
  | core => 0
  | seven => H m
  | up u => ca m u
  | down u => if i=1 then vb m u else -cb m u

def rate (b m r p : Nat) : Int :=
  if p%2=1 then wa m ((b+1-p)/2) (family r)
  else wb m ((b-p)/2) (family r)

theorem wa_ok {b i : Nat} (hb : b%2=0) (hi : 2*i ≤ b) (r m : Nat) :
    rate b m r (A b i) = wa m i (family r) := by
  simp [rate,A, show (b+1-2*i)%2=1 by omega,show (b+1-(b+1-2*i))/2=i by omega]

theorem wb_ok {b i : Nat} (hb : b%2=0) (hi : 2*i ≤ b) (r m : Nat) :
    rate b m r (B b i) = wb m i (family r) := by
  simp [rate,B,show (b-2*i)%2≠1 by omega,show (b-(b-2*i))/2=i by omega]

theorem sizes {m : Nat} (hm : 10 ≤ m) :
    100*(m:Int) ≤ K m ∧ 0 < K m := by
  have h := Int.mul_le_mul_of_nonneg_left (show 10 ≤ (m:Int) by omega)
    (show 0 ≤ 10*(m:Int) by omega)
  rw [Int.mul_comm _ 10,←Int.mul_assoc,show (10:Int)*10=100 by rfl] at h
  unfold K
  omega

theorem up_size {m u : Nat} (h : 5 ≤ u ∧ u < m) :
    P m < ca m u ∧ ca m u < H m ∧ T m + 2*(u:Int) < va m u := by
  have sq := Int.mul_nonneg (show 0 ≤ (u:Int)-4 by omega) (show 0 ≤ (u:Int)-4 by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at sq
  unfold ca H va
  omega

theorem dn_size {m u : Nat} (h : 5 ≤ u ∧ u < m) (hm : 10 ≤ m) :
    0 < cb m u ∧ cb m u < K m ∧ 0 < vb m u ∧ vb m u < K m := by
  have sz := sizes hm
  have sq := Int.mul_nonneg (show 0 ≤ (u:Int)-4 by omega) (show 0 ≤ (u:Int)-4 by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at sq
  have mo := Int.mul_le_mul_of_nonneg_left (show (u:Int) ≤ m by omega) (Int.ofNat_nonneg u)
  have mo' := Int.mul_le_mul_of_nonneg_right (show (u:Int) ≤ m by omega) (Int.ofNat_nonneg m)
  unfold cb vb
  unfold K at *
  rw [Int.mul_assoc] at sz
  rw [Int.mul_assoc,Int.mul_assoc 3]
  omega

def Margin (k : Kind) (x y : Int) :=
  x ≤ y ∧ (x = y → k = pos ∨ k = neg ∨ k = core ∨ k = seven)

def Initial (r : Nat) := r < 10

theorem family_ok {m r : Nat} (hr : r < m) : Ok m (family r) := by
  unfold family
  split
  · split <;> first | trivial | (split <;> first | trivial | (split <;> trivial))
  split <;> simp [Ok] <;> omega

theorem initial {r : Nat} (h : family r = pos ∨ family r = neg ∨ family r = core ∨ family r = seven) :
    r < 10 := by
  by_cases hr : r < 10
  · exact hr
  simp only [family,hr,if_false] at h
  split at h <;> simp at h

theorem up_eq {r u : Nat} (h : family r = up u) : r=2*u := by
  unfold family at h
  split at h
  · split at h <;> first | contradiction | (split at h <;> first | contradiction | (split at h <;> contradiction))
  split at h <;> simp at h <;> omega

theorem down_eq {r u : Nat} (h : family r = down u) : r=2*u+1 := by
  unfold family at h
  split at h
  · split at h <;> first | contradiction | (split at h <;> first | contradiction | (split at h <;> contradiction))
  split at h <;> simp at h <;> omega
