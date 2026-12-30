import Insert
import Start
import RigidProof
import Small5

namespace Seed
open Strip Rigid Multiplication

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def size5 (b : Nat) := (15*b+1)/2

private def row0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | _ => 4

private theorem in0 (r : Nat) (hr : r<5) : row0 r < 5 := by
  unfold row0; split <;> omega
private theorem mono0 (r j : Nat) (hr : r<5) (hj : j<5) (h : row0 r = row0 j) :
    r = j := by
  have chk : allBelow 5 (fun x => allBelow 5 (fun y =>
      decide (row0 x = row0 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use0 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 0)
    (hs : Prepared (fun b r => five b (row0 r)) a 5 G)
    (len : 1+2*5*a-G = size5 a) (k : Nat) :
    let b := a+5*(2*k)
    ∃ x, x.length = size5 b ∧ EnoughByAnswer (times b 5 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_five (b := a+5*(2*k)) (by omega) (by omega))
    row0 in0 mono0
  have g := Strip.restrict (five_grows w) row0 in0
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size5] at len ⊢
  omega

private theorem seed16 : Prepared (fun b r => five b (row0 r)) 16 5 41 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) (A := table [9, 14, 0, 1, 14])
    (s := mask [22356, 60066, 39591, 21686, 50524]) (by decide)

private theorem seed18 : Prepared (fun b r => five b (row0 r)) 18 5 46 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (A := table [17, 16, 0, 1, 1])
    (s := mask [218452, 240296, 173675, 79062, 143822]) (by decide)

private theorem seed20 : Prepared (fun b r => five b (row0 r)) 20 5 51 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (A := table [11, 18, 0, 1, 18])
    (s := mask [351572, 961192, 699051, 314574, 838860]) (by decide)

private theorem seed22 : Prepared (fun b r => five b (row0 r)) 22 5 56 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (A := table [13, 20, 0, 1, 20])
    (s := mask [1406292, 3844776, 2791851, 1397966, 3235020]) (by decide)

private theorem seed24 : Prepared (fun b r => five b (row0 r)) 24 5 61 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (A := table [13, 22, 0, 1, 22])
    (s := mask [5600596, 15379112, 10922651, 5584086, 13054412]) (by decide)

private def row1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | _ => 3

private theorem in1 (r : Nat) (hr : r<5) : row1 r < 10 := by
  unfold row1; split <;> omega
private theorem mono1 (r j : Nat) (hr : r<5) (hj : j<5) (h : row1 r = row1 j) :
    r = j := by
  have chk : allBelow 5 (fun x => allBelow 5 (fun y =>
      decide (row1 x = row1 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use1 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 1)
    (hs : Prepared (fun b r => odd b (row1 r)) a 5 G)
    (len : 1+2*5*a-G = size5 a) (k : Nat) :
    let b := a+5*(2*k)
    ∃ x, x.length = size5 b ∧ EnoughByAnswer (times b 5 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_odd (b := a+5*(2*k)) (by omega) (by omega))
    row1 in1 mono1
  have g := Strip.restrict (odd_grows w) row1 in1
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size5] at len ⊢
  omega

private theorem seed17 : Prepared (fun b r => odd b (row1 r)) 17 5 43 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) (A := table [0, 0, 0, 16, 16])
    (s := mask [87253, 43691, 14567, 109224, 99698]) (by decide)

private theorem seed19 : Prepared (fun b r => odd b (row1 r)) 19 5 48 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (A := table [0, 0, 17, 18, 18])
    (s := mask [314581, 158379, 418478, 436904, 398818]) (by decide)

private theorem seed21 : Prepared (fun b r => odd b (row1 r)) 21 5 53 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (A := table [0, 20, 19, 10, 20])
    (s := mask [1397973, 1677738, 1677486, 700072, 1625292]) (by decide)

private theorem seed23 : Prepared (fun b r => odd b (row1 r)) 23 5 58 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (A := table [0, 0, 21, 22, 22])
    (s := mask [5583573, 2533787, 6469820, 6990504, 6982888]) (by decide)

private theorem seed25 : Prepared (fun b r => odd b (row1 r)) 25 5 63 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) (A := table [0, 0, 0, 24, 24])
    (s := mask [22369493, 11184811, 17719997, 27962024, 27818104]) (by decide)

private theorem large (a : Nat) (ha : 16 ≤ a) (ha' : a < 26) (k : Nat) :
    let b := a+5*(2*k)
    ∃ x, x.length = size5 b ∧ EnoughByAnswer (times b 5 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have opts : a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact use0 (by decide) (by decide) seed16 (by decide) k
  · exact use1 (by decide) (by decide) seed17 (by decide) k
  · exact use0 (by decide) (by decide) seed18 (by decide) k
  · exact use1 (by decide) (by decide) seed19 (by decide) k
  · exact use0 (by decide) (by decide) seed20 (by decide) k
  · exact use1 (by decide) (by decide) seed21 (by decide) k
  · exact use0 (by decide) (by decide) seed22 (by decide) k
  · exact use1 (by decide) (by decide) seed23 (by decide) k
  · exact use0 (by decide) (by decide) seed24 (by decide) k
  · exact use1 (by decide) (by decide) seed25 (by decide) k

theorem upper5 (b : Nat) (hb : 5<b) :
    ∃ x, x.length = size5 b ∧ EnoughByAnswer (times b 5 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  by_cases h : b < 16
  · have opts : b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact case5_6
    · exact case5_7
    · exact case5_8
    · exact case5_9
    · exact case5_10
    · exact case5_11
    · exact case5_12
    · exact case5_13
    · exact case5_14
    · exact case5_15
  generalize ha : 16+(b-16)%10 = a
  generalize hk : (b-16)/10 = k
  have he : b = a+5*(2*k) := by omega
  have ge : 16 ≤ a := by omega
  have lt : a < 26 := by omega
  clear ha hk
  subst b
  exact large a ge lt k

#print axioms upper5
end Seed
