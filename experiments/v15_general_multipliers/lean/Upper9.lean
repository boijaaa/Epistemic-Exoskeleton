import Insert
import Start
import RigidProof
import Small9

namespace Seed
open Strip Rigid Multiplication

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def size9 (b : Nat) := 27*b/2+3

private def row0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | _ => 8

private theorem in0 (r : Nat) (hr : r<9) : row0 r < 10 := by
  unfold row0; split <;> omega
private theorem mono0 (r j : Nat) (hr : r<9) (hj : j<9) (h : row0 r = row0 j) :
    r = j := by
  have chk : allBelow 9 (fun x => allBelow 9 (fun y =>
      decide (row0 x = row0 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use0 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 0)
    (hs : Prepared (fun b r => even b (row0 r)) a 9 G)
    (len : 1+2*9*a-G = size9 a) (k : Nat) :
    let b := a+9*(2*k)
    ∃ x, x.length = size9 b ∧ EnoughByAnswer (times b 9 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_even (b := a+9*(2*k)) (by omega) (by omega))
    row0 in0 mono0
  have g := Strip.restrict (even_grows w) row0 in0
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size9] at len ⊢
  omega

private theorem seed16 : Prepared (fun b r => even b (row0 r)) 16 9 70 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) (A := table [2, 0, 0, 15, 1, 1, 1, 14, 0])
    (s := mask [10988, 10923, 46289, 46290, 42650, 23750, 5462, 58026, 34987]) (by decide)

private theorem seed18 : Prepared (fun b r => even b (row0 r)) 18 9 79 :=
  parts (D := table [11, 2, 15, 1, 0, 16, 10, 9, 4, 12, 8, 5, 13, 3, 14, 6, 17, 7]) (A := table [0, 2, 0, 0, 0, 1, 15, 6, 2])
    (s := mask [166571, 145582, 184785, 43699, 87381, 89174, 54612, 166634, 75950]) (by decide)

private theorem seed20 : Prepared (fun b r => even b (row0 r)) 20 9 88 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (A := table [4, 2, 0, 19, 1, 3, 1, 18, 0])
    (s := mask [682170, 174766, 619729, 709842, 693930, 380136, 87382, 830122, 819883]) (by decide)

private theorem seed22 : Prepared (fun b r => even b (row0 r)) 22 9 97 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (A := table [2, 2, 0, 21, 1, 3, 19, 20, 0])
    (s := mask [699054, 699110, 2446677, 2968276, 2714266, 1400012, 873812, 3713706, 3539627]) (by decide)

private theorem seed24 : Prepared (fun b r => even b (row0 r)) 24 9 106 :=
  parts (D := table [6, 4, 18, 17, 19, 2, 9, 15, 1, 12, 13, 10, 7, 0, 23, 14, 16, 22, 20, 5, 11, 3, 21, 8]) (A := table [0, 2, 0, 0, 0, 1, 19, 6, 4])
    (s := mask [2796265, 2796262, 5600341, 2796203, 5592409, 6165846, 1922388, 8563438, 13118138]) (by decide)

private theorem seed26 : Prepared (fun b r => even b (row0 r)) 26 9 115 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (A := table [2, 2, 0, 0, 1, 3, 23, 24, 0])
    (s := mask [59926764, 36350694, 39154773, 21843125, 40479402, 22371420, 13981012, 59419306, 20742827]) (by decide)

private theorem seed28 : Prepared (fun b r => even b (row0 r)) 28 9 124 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (A := table [2, 2, 0, 0, 1, 3, 25, 26, 2])
    (s := mask [191154350, 204126438, 22377683, 87348437, 161917354, 89595112, 55924052, 237677226, 95716014]) (by decide)

private theorem seed30 : Prepared (fun b r => even b (row0 r)) 30 9 133 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) (A := table [4, 2, 3, 0, 1, 3, 27, 28, 2])
    (s := mask [748316858, 581610158, 626349528, 357389013, 644455078, 357915852, 425022804, 950708906, 394633390]) (by decide)

private theorem seed32 : Prepared (fun b r => even b (row0 r)) 32 9 142 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) (A := table [4, 2, 3, 0, 1, 1, 29, 30, 2])
    (s := mask [715827898, 2561335982, 2505397720, 1431516373, 2845484714, 3310827718, 1700091220, 3802835626, 1599146158]) (by decide)

private def row1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 6
  | 7 => 8
  | _ => 9

private theorem in1 (r : Nat) (hr : r<9) : row1 r < 10 := by
  unfold row1; split <;> omega
private theorem mono1 (r j : Nat) (hr : r<9) (hj : j<9) (h : row1 r = row1 j) :
    r = j := by
  have chk : allBelow 9 (fun x => allBelow 9 (fun y =>
      decide (row1 x = row1 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use1 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 1)
    (hs : Prepared (fun b r => odd b (row1 r)) a 9 G)
    (len : 1+2*9*a-G = size9 a) (k : Nat) :
    let b := a+9*(2*k)
    ∃ x, x.length = size9 b ∧ EnoughByAnswer (times b 9 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_odd (b := a+9*(2*k)) (by omega) (by omega))
    row1 in1 mono1
  have g := Strip.restrict (odd_grows w) row1 in1
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size9] at len ⊢
  omega

private theorem seed17 : Prepared (fun b r => odd b (row1 r)) 17 9 75 :=
  parts (D := table [14, 4, 16, 5, 10, 8, 6, 2, 13, 9, 15, 0, 1, 7, 12, 3, 11]) (A := table [0, 0, 15, 16, 0, 0, 15, 0, 11])
    (s := mask [53939, 22875, 101038, 109194, 5469, 66933, 120084, 2809, 67822]) (by decide)

private theorem seed19 : Prepared (fun b r => odd b (row1 r)) 19 9 84 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (A := table [0, 0, 0, 18, 16, 16, 17, 15, 15])
    (s := mask [349397, 92779, 43695, 436874, 87382, 333172, 480592, 43694, 491754]) (by decide)

private theorem seed21 : Prepared (fun b r => odd b (row1 r)) 21 9 93 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (A := table [0, 0, 0, 20, 18, 18, 19, 17, 15])
    (s := mask [1387733, 371367, 174767, 1747594, 349526, 1340532, 1922324, 174828, 1933546]) (by decide)

private theorem seed23 : Prepared (fun b r => odd b (row1 r)) 23 9 102 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (A := table [0, 22, 0, 22, 22, 18, 21, 19, 19])
    (s := mask [5428405, 5936790, 699055, 6990474, 4543830, 4543860, 7689552, 699066, 7151850]) (by decide)

private theorem seed25 : Prepared (fun b r => odd b (row1 r)) 25 9 111 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) (A := table [0, 24, 0, 24, 0, 20, 23, 23, 21])
    (s := mask [22369461, 23766698, 2796207, 27961994, 1398103, 18175472, 30758164, 9103546, 32508650]) (by decide)

private theorem seed27 : Prepared (fun b r => odd b (row1 r)) 27 9 120 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (A := table [0, 0, 0, 26, 0, 24, 25, 25, 23])
    (s := mask [81089749, 44739243, 11184815, 111848074, 5594199, 85284212, 123032912, 36350700, 130359530]) (by decide)

private theorem seed29 : Prepared (fun b r => odd b (row1 r)) 29 9 129 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (A := table [0, 28, 0, 28, 0, 26, 27, 27, 25])
    (s := mask [324359381, 443198058, 44739303, 447392394, 22369623, 341136756, 492131604, 145402604, 457779434]) (by decide)

private theorem seed31 : Prepared (fun b r => odd b (row1 r)) 31 9 138 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]) (A := table [0, 0, 0, 30, 0, 28, 29, 29, 27])
    (s := mask [1431516373, 715827883, 194554543, 1789569674, 206926167, 1364547056, 1968526672, 581610220, 2036138218]) (by decide)

private theorem seed33 : Prepared (fun b r => odd b (row1 r)) 33 9 147 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (A := table [0, 32, 31, 32, 0, 30, 31, 31, 29])
    (s := mask [5154100437, 7157999274, 2863555246, 7158278794, 389109197, 5458187636, 7874106644, 2326440622, 7324469994]) (by decide)

private theorem large (a : Nat) (ha : 16 ≤ a) (ha' : a < 34) (k : Nat) :
    let b := a+9*(2*k)
    ∃ x, x.length = size9 b ∧ EnoughByAnswer (times b 9 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have opts : a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 ∨ a=32 ∨ a=33 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem upper9 (b : Nat) (hb : 9<b) :
    ∃ x, x.length = size9 b ∧ EnoughByAnswer (times b 9 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  by_cases h : b < 16
  · have opts : b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl
    · exact case9_10
    · exact case9_11
    · exact case9_12
    · exact case9_13
    · exact case9_14
    · exact case9_15
  generalize ha : 16+(b-16)%18 = a
  generalize hk : (b-16)/18 = k
  have he : b = a+9*(2*k) := by omega
  have ge : 16 ≤ a := by omega
  have lt : a < 34 := by omega
  clear ha hk
  subst b
  exact large a ge lt k

#print axioms upper9
end Seed
