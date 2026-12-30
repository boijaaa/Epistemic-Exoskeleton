import Insert
import Start
import RigidProof
import Small10

namespace Seed
open Strip Rigid Multiplication

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def size10 (b : Nat) := 15*b+4+(if b%2=0 then 1 else 0)

private def row0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | _ => 9

private theorem in0 (r : Nat) (hr : r<10) : row0 r < 10 := by
  unfold row0; split <;> omega
private theorem mono0 (r j : Nat) (hr : r<10) (hj : j<10) (h : row0 r = row0 j) :
    r = j := by
  have chk : allBelow 10 (fun x => allBelow 10 (fun y =>
      decide (row0 x = row0 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use0 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 0)
    (hs : Prepared (fun b r => even b (row0 r)) a 10 G)
    (len : 1+2*10*a-G = size10 a) (k : Nat) :
    let b := a+10*(2*k)
    ∃ x, x.length = size10 b ∧ EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_even (b := a+10*(2*k)) (by omega) (by omega))
    row0 in0 mono0
  have g := Strip.restrict (even_grows w) row0 in0
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size10] at len ⊢
  split at len <;> split <;> omega

private theorem seed16 : Prepared (fun b r => even b (row0 r)) 16 10 76 :=
  parts (D := table [0, 8, 9, 1, 12, 4, 10, 2, 5, 13, 3, 6, 14, 7, 11, 15]) (A := table [4, 2, 3, 0, 0, 3, 13, 0, 4, 5])
    (s := mask [41720, 14510, 38236, 10925, 26005, 50524, 13652, 41643, 10426, 49268]) (by decide)

private theorem seed18 : Prepared (fun b r => even b (row0 r)) 18 10 86 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (A := table [2, 0, 0, 17, 1, 1, 1, 16, 0, 7])
    (s := mask [123116, 141995, 160977, 185514, 169626, 89286, 21846, 232106, 41643, 5588]) (by decide)

private theorem seed20 : Prepared (fun b r => even b (row0 r)) 20 10 96 :=
  parts (D := table [4, 11, 7, 14, 19, 1, 8, 16, 13, 6, 15, 5, 17, 9, 3, 18, 12, 0, 2, 10]) (A := table [0, 0, 0, 0, 0, 1, 11, 18, 2, 1])
    (s := mask [508075, 174763, 746581, 174763, 349525, 349638, 89428, 928426, 43694, 787798]) (by decide)

private theorem seed22 : Prepared (fun b r => even b (row0 r)) 22 10 106 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (A := table [4, 2, 3, 0, 1, 1, 15, 20, 0, 1])
    (s := mask [1730746, 2501350, 2454744, 709843, 2774698, 1400006, 382292, 3713706, 434859, 2688342]) (by decide)

private theorem seed24 : Prepared (fun b r => even b (row0 r)) 24 10 116 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (A := table [2, 2, 0, 23, 1, 1, 21, 22, 0, 1])
    (s := mask [3827886, 2796206, 9786833, 11881172, 10857114, 5592518, 3495252, 13281962, 4860587, 10785878]) (by decide)

private theorem seed26 : Prepared (fun b r => even b (row0 r)) 26 10 126 :=
  parts (D := table [24, 16, 11, 17, 4, 14, 18, 5, 20, 23, 21, 15, 3, 22, 10, 7, 13, 1, 9, 25, 2, 12, 19, 6, 0, 8]) (A := table [4, 0, 5, 0, 0, 0, 19, 18, 2, 7])
    (s := mask [63037688, 12116707, 22504564, 11185323, 22369621, 22376789, 6116692, 42904234, 27306670, 37454036]) (by decide)

private theorem seed28 : Prepared (fun b r => even b (row0 r)) 28 10 136 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (A := table [2, 2, 0, 27, 1, 3, 25, 26, 0, 1])
    (s := mask [48802540, 44739302, 156595285, 223163572, 162113190, 89478492, 55924052, 237677226, 11184811, 237211734]) (by decide)

private theorem seed30 : Prepared (fun b r => even b (row0 r)) 30 10 146 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) (A := table [4, 2, 0, 0, 1, 3, 27, 28, 6, 1])
    (s := mask [764823738, 816491238, 89486423, 349392085, 647654054, 357915880, 223696212, 950708906, 44739306, 732074070]) (by decide)

private theorem seed32 : Prepared (fun b r => even b (row0 r)) 32 10 156 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) (A := table [2, 2, 0, 0, 1, 3, 29, 30, 2, 28])
    (s := mask [3773614254, 2341120686, 357914067, 1398067925, 2594609834, 1461017832, 894784852, 3802835626, 178956974, 3065155668]) (by decide)

private theorem seed34 : Prepared (fun b r => even b (row0 r)) 34 10 166 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]) (A := table [4, 2, 3, 0, 1, 3, 31, 32, 2, 30])
    (s := mask [15147231418, 9306679982, 1431655898, 5718225613, 10312329898, 5733970380, 6800364884, 15211342506, 715827886, 12759909460]) (by decide)

private def row1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 6
  | 7 => 8
  | 8 => 9
  | _ => 5

private theorem in1 (r : Nat) (hr : r<10) : row1 r < 10 := by
  unfold row1; split <;> omega
private theorem mono1 (r j : Nat) (hr : r<10) (hj : j<10) (h : row1 r = row1 j) :
    r = j := by
  have chk : allBelow 10 (fun x => allBelow 10 (fun y =>
      decide (row1 x = row1 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use1 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 1)
    (hs : Prepared (fun b r => odd b (row1 r)) a 10 G)
    (len : 1+2*10*a-G = size10 a) (k : Nat) :
    let b := a+10*(2*k)
    ∃ x, x.length = size10 b ∧ EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_odd (b := a+10*(2*k)) (by omega) (by omega))
    row1 in1 mono1
  have g := Strip.restrict (odd_grows w) row1 in1
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size10] at len ⊢
  split at len <;> split <;> omega

private theorem seed17 : Prepared (fun b r => odd b (row1 r)) 17 10 82 :=
  parts (D := table [15, 2, 9, 8, 10, 4, 6, 3, 0, 14, 7, 13, 16, 5, 1, 12, 11]) (A := table [0, 0, 15, 14, 0, 12, 0, 0, 0, 14])
    (s := mask [43725, 26971, 115374, 60042, 5463, 102772, 87377, 2809, 33515, 16884]) (by decide)

private theorem seed19 : Prepared (fun b r => odd b (row1 r)) 19 10 92 :=
  parts (D := table [17, 14, 13, 4, 6, 9, 1, 15, 5, 12, 7, 16, 11, 2, 8, 10, 3, 18, 0]) (A := table [0, 0, 17, 18, 0, 0, 13, 17, 13, 14])
    (s := mask [175277, 87399, 232110, 436874, 21847, 267761, 357712, 205560, 467178, 50294]) (by decide)

private theorem seed21 : Prepared (fun b r => odd b (row1 r)) 21 10 102 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (A := table [0, 0, 0, 20, 18, 16, 19, 17, 15, 20])
    (s := mask [1397973, 415339, 174767, 1747594, 349526, 1135988, 1922384, 174766, 633066, 1753174]) (by decide)

private theorem seed23 : Prepared (fun b r => odd b (row1 r)) 23 10 112 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (A := table [0, 0, 0, 22, 20, 0, 21, 19, 19, 22])
    (s := mask [5590229, 2796203, 1860271, 6990474, 1514694, 4289653, 7689492, 699066, 2730218, 6459612]) (by decide)

private theorem seed25 : Prepared (fun b r => odd b (row1 r)) 25 10 122 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) (A := table [0, 24, 0, 24, 22, 20, 23, 21, 19, 24])
    (s := mask [22238421, 23747222, 2796207, 27961994, 5592406, 18175472, 30758164, 2796218, 9087722, 27660630]) (by decide)

private theorem seed27 : Prepared (fun b r => odd b (row1 r)) 27 10 132 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (A := table [0, 26, 25, 26, 26, 22, 25, 23, 23, 22])
    (s := mask [87373013, 94742182, 44739246, 111848074, 72701270, 72701300, 123032852, 11184826, 42642154, 40469598]) (by decide)

private theorem seed29 : Prepared (fun b r => odd b (row1 r)) 29 10 142 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (A := table [0, 28, 0, 28, 0, 24, 27, 27, 25, 28])
    (s := mask [357913813, 447392422, 44739303, 447392394, 22371415, 290813044, 492131604, 145402616, 170568426, 447349086]) (by decide)

private theorem seed31 : Prepared (fun b r => odd b (row1 r)) 31 10 152 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]) (A := table [0, 0, 0, 30, 0, 28, 29, 29, 27, 30])
    (s := mask [1295340757, 715827879, 237680815, 1789569674, 89507159, 1364546932, 1968526672, 581610232, 682273514, 1806206038]) (by decide)

private theorem seed33 : Prepared (fun b r => odd b (row1 r)) 33 10 162 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (A := table [0, 0, 0, 32, 0, 30, 31, 31, 29, 32])
    (s := mask [5189752021, 2859117227, 774605487, 7158278794, 827675991, 5458187636, 7874106704, 2326440696, 2729158890, 7224726614]) (by decide)

private theorem seed35 : Prepared (fun b r => odd b (row1 r)) 35 10 172 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]) (A := table [0, 34, 0, 34, 0, 32, 33, 33, 31, 34])
    (s := mask [20759000277, 28633114282, 2877991599, 28633115274, 3310818765, 21832750452, 31496426832, 9305762540, 10916375274, 28759917654]) (by decide)

private theorem large (a : Nat) (ha : 16 ≤ a) (ha' : a < 36) (k : Nat) :
    let b := a+10*(2*k)
    ∃ x, x.length = size10 b ∧ EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have opts : a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 ∨ a=32 ∨ a=33 ∨ a=34 ∨ a=35 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact use0 (by decide) (by decide) seed28 (by decide) k
  · exact use1 (by decide) (by decide) seed29 (by decide) k
  · exact use0 (by decide) (by decide) seed30 (by decide) k
  · exact use1 (by decide) (by decide) seed31 (by decide) k
  · exact use0 (by decide) (by decide) seed32 (by decide) k
  · exact use1 (by decide) (by decide) seed33 (by decide) k
  · exact use0 (by decide) (by decide) seed34 (by decide) k
  · exact use1 (by decide) (by decide) seed35 (by decide) k

theorem upper10 (b : Nat) (hb : 10<b) :
    ∃ x, x.length = size10 b ∧ EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  by_cases h : b < 16
  · have opts : b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl
    · exact case10_11
    · exact case10_12
    · exact case10_13
    · exact case10_14
    · exact case10_15
  generalize ha : 16+(b-16)%20 = a
  generalize hk : (b-16)/20 = k
  have he : b = a+10*(2*k) := by omega
  have ge : 16 ≤ a := by omega
  have lt : a < 36 := by omega
  clear ha hk
  subst b
  exact large a ge lt k

#print axioms upper10
end Seed
