import Insert
import Start
import RigidProof
import Small6

namespace Seed
open Strip Rigid Multiplication

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def size6 (b : Nat) := 9*b+1

private def row0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 5

private theorem in0 (r : Nat) (hr : r<6) : row0 r < 10 := by
  unfold row0; split <;> omega
private theorem mono0 (r j : Nat) (hr : r<6) (hj : j<6) (h : row0 r = row0 j) :
    r = j := by
  have chk : allBelow 6 (fun x => allBelow 6 (fun y =>
      decide (row0 x = row0 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use0 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 0)
    (hs : Prepared (fun b r => even b (row0 r)) a 6 G)
    (len : 1+2*6*a-G = size6 a) (k : Nat) :
    let b := a+6*(2*k)
    ∃ x, x.length = size6 b ∧ EnoughByAnswer (times b 6 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_even (b := a+6*(2*k)) (by omega) (by omega))
    row0 in0 mono0
  have g := Strip.restrict (even_grows w) row0 in0
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size6] at len ⊢
  omega

private theorem seed16 : Prepared (fun b r => even b (row0 r)) 16 6 48 :=
  parts (D := table [15, 7, 0, 8, 4, 5, 14, 2, 9, 1, 13, 6, 11, 12, 3, 10]) (A := table [4, 2, 3, 0, 0, 0])
    (s := mask [57530, 10926, 46296, 10923, 25957, 57825]) (by decide)

private theorem seed18 : Prepared (fun b r => even b (row0 r)) 18 6 54 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (A := table [2, 2, 0, 17, 1, 1])
    (s := mask [43756, 142054, 160853, 216244, 158378, 237910]) (by decide)

private theorem seed20 : Prepared (fun b r => even b (row0 r)) 20 6 60 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (A := table [2, 2, 0, 19, 1, 3])
    (s := mask [190638, 567982, 611793, 873172, 694950, 960632]) (by decide)

private theorem seed22 : Prepared (fun b r => even b (row0 r)) 22 6 66 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (A := table [2, 2, 3, 21, 1, 1])
    (s := mask [699054, 2515630, 2446808, 3364052, 2795178, 3844294]) (by decide)

private theorem seed24 : Prepared (fun b r => even b (row0 r)) 24 6 72 :=
  parts (D := table [8, 5, 12, 10, 1, 16, 18, 19, 0, 23, 22, 21, 7, 14, 15, 11, 6, 9, 2, 17, 13, 4, 3, 20]) (A := table [4, 0, 3, 0, 1, 1])
    (s := mask [11676408, 2796203, 11818332, 2804939, 5593494, 12961110]) (by decide)

private theorem seed26 : Prepared (fun b r => even b (row0 r)) 26 6 78 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (A := table [4, 2, 3, 25, 1, 3])
    (s := mask [27691768, 36411580, 39281756, 53826764, 43621034, 61021388]) (by decide)

private def row1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 3
  | _ => 4

private theorem in1 (r : Nat) (hr : r<6) : row1 r < 10 := by
  unfold row1; split <;> omega
private theorem mono1 (r j : Nat) (hr : r<6) (hj : j<6) (h : row1 r = row1 j) :
    r = j := by
  have chk : allBelow 6 (fun x => allBelow 6 (fun y =>
      decide (row1 x = row1 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use1 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 1)
    (hs : Prepared (fun b r => odd b (row1 r)) a 6 G)
    (len : 1+2*6*a-G = size6 a) (k : Nat) :
    let b := a+6*(2*k)
    ∃ x, x.length = size6 b ∧ EnoughByAnswer (times b 6 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_odd (b := a+6*(2*k)) (by omega) (by omega))
    row1 in1 mono1
  have g := Strip.restrict (odd_grows w) row1 in1
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size6] at len ⊢
  omega

private theorem seed17 : Prepared (fun b r => odd b (row1 r)) 17 6 51 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) (A := table [0, 0, 0, 16, 16, 14])
    (s := mask [85205, 43687, 10927, 109194, 71032, 122996]) (by decide)

private theorem seed19 : Prepared (fun b r => odd b (row1 r)) 19 6 57 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (A := table [0, 18, 0, 18, 18, 16])
    (s := mask [316621, 432806, 43695, 436874, 312696, 460148]) (by decide)

private theorem seed21 : Prepared (fun b r => odd b (row1 r)) 21 6 63 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (A := table [0, 0, 0, 20, 20, 18])
    (s := mask [1258709, 698027, 174767, 1747594, 1143154, 2007280]) (by decide)

private theorem seed23 : Prepared (fun b r => odd b (row1 r)) 23 6 69 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (A := table [0, 22, 0, 22, 22, 20])
    (s := mask [5033165, 6728362, 4598447, 6990504, 4543948, 7393776]) (by decide)

private theorem seed25 : Prepared (fun b r => odd b (row1 r)) 25 6 75 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) (A := table [0, 24, 0, 24, 24, 22])
    (s := mask [22369493, 26843818, 18454703, 27961994, 18664680, 29447540]) (by decide)

private theorem seed27 : Prepared (fun b r => odd b (row1 r)) 27 6 81 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (A := table [0, 0, 0, 26, 26, 24])
    (s := mask [89339093, 40544939, 73578685, 111848074, 104011240, 128590964]) (by decide)

private theorem large (a : Nat) (ha : 16 ≤ a) (ha' : a < 28) (k : Nat) :
    let b := a+6*(2*k)
    ∃ x, x.length = size6 b ∧ EnoughByAnswer (times b 6 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have opts : a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact use0 (by decide) (by decide) seed26 (by decide) k
  · exact use1 (by decide) (by decide) seed27 (by decide) k

theorem upper6 (b : Nat) (hb : 6<b) :
    ∃ x, x.length = size6 b ∧ EnoughByAnswer (times b 6 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  by_cases h : b < 16
  · have opts : b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact case6_7
    · exact case6_8
    · exact case6_9
    · exact case6_10
    · exact case6_11
    · exact case6_12
    · exact case6_13
    · exact case6_14
    · exact case6_15
  generalize ha : 16+(b-16)%12 = a
  generalize hk : (b-16)/12 = k
  have he : b = a+6*(2*k) := by omega
  have ge : 16 ≤ a := by omega
  have lt : a < 28 := by omega
  clear ha hk
  subst b
  exact large a ge lt k

#print axioms upper6
end Seed
