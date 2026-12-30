import Insert
import Start
import RigidProof
import Small8

namespace Seed
open Strip Rigid Multiplication

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def size8 (b : Nat) := 12*b+2

private def row0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | _ => 7

private theorem in0 (r : Nat) (hr : r<8) : row0 r < 10 := by
  unfold row0; split <;> omega
private theorem mono0 (r j : Nat) (hr : r<8) (hj : j<8) (h : row0 r = row0 j) :
    r = j := by
  have chk : allBelow 8 (fun x => allBelow 8 (fun y =>
      decide (row0 x = row0 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use0 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 0)
    (hs : Prepared (fun b r => even b (row0 r)) a 8 G)
    (len : 1+2*8*a-G = size8 a) (k : Nat) :
    let b := a+8*(2*k)
    ∃ x, x.length = size8 b ∧ EnoughByAnswer (times b 8 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_even (b := a+8*(2*k)) (by omega) (by omega))
    row0 in0 mono0
  have g := Strip.restrict (even_grows w) row0 in0
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size8] at len ⊢
  omega

private theorem seed16 : Prepared (fun b r => even b (row0 r)) 16 8 63 :=
  parts (D := table [9, 13, 1, 11, 4, 5, 12, 10, 7, 0, 8, 3, 2, 15, 14, 6]) (A := table [0, 2, 0, 15, 0, 0, 0, 8])
    (s := mask [57577, 14524, 21845, 53964, 22885, 21845, 5461, 41898]) (by decide)

private theorem seed18 : Prepared (fun b r => even b (row0 r)) 18 8 71 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) (A := table [4, 2, 0, 0, 1, 3, 15, 16])
    (s := mask [59578, 141998, 29907, 46291, 169642, 125160, 230740, 232106]) (by decide)

private theorem seed20 : Prepared (fun b r => even b (row0 r)) 20 8 79 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (A := table [2, 2, 0, 19, 1, 1, 17, 18])
    (s := mask [174766, 174766, 611669, 742100, 617114, 351430, 922964, 928426]) (by decide)

private theorem seed22 : Prepared (fun b r => even b (row0 r)) 22 8 87 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (A := table [2, 2, 0, 21, 1, 1, 19, 20])
    (s := mask [699054, 699110, 2446677, 3486900, 2533034, 1433942, 3691860, 3713706]) (by decide)

private theorem seed24 : Prepared (fun b r => even b (row0 r)) 24 8 95 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (A := table [2, 2, 0, 0, 1, 1, 21, 22])
    (s := mask [3050220, 9087718, 9794645, 5459125, 10119850, 6086998, 14767444, 14854826]) (by decide)

private theorem seed26 : Prepared (fun b r => even b (row0 r)) 26 8 103 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (A := table [2, 2, 0, 25, 1, 3, 23, 24])
    (s := mask [15517870, 36407982, 5592531, 55366356, 40278694, 54054008, 59069780, 59419306]) (by decide)

private theorem seed28 : Prepared (fun b r => even b (row0 r)) 28 8 111 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) (A := table [4, 2, 3, 0, 1, 1, 25, 26])
    (s := mask [45834426, 160082606, 156587480, 89339085, 177842858, 216674646, 236279124, 237677226]) (by decide)

private theorem seed30 : Prepared (fun b r => even b (row0 r)) 30 8 119 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]) (A := table [2, 2, 3, 29, 1, 3, 27, 28])
    (s := mask [178956974, 644229806, 626349404, 861230292, 715548330, 858994892, 425022804, 950708906]) (by decide)

private def row1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 6
  | _ => 8

private theorem in1 (r : Nat) (hr : r<8) : row1 r < 10 := by
  unfold row1; split <;> omega
private theorem mono1 (r j : Nat) (hr : r<8) (hj : j<8) (h : row1 r = row1 j) :
    r = j := by
  have chk : allBelow 8 (fun x => allBelow 8 (fun y =>
      decide (row1 x = row1 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use1 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 1)
    (hs : Prepared (fun b r => odd b (row1 r)) a 8 G)
    (len : 1+2*8*a-G = size8 a) (k : Nat) :
    let b := a+8*(2*k)
    ∃ x, x.length = size8 b ∧ EnoughByAnswer (times b 8 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_odd (b := a+8*(2*k)) (by omega) (by omega))
    row1 in1 mono1
  have g := Strip.restrict (odd_grows w) row1 in1
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size8] at len ⊢
  omega

private theorem seed17 : Prepared (fun b r => odd b (row1 r)) 17 8 67 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) (A := table [0, 0, 0, 16, 14, 14, 15, 15])
    (s := mask [87253, 21851, 10927, 109194, 21846, 83316, 120144, 51386]) (by decide)

private theorem seed19 : Prepared (fun b r => odd b (row1 r)) 19 8 75 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (A := table [0, 0, 0, 18, 16, 14, 17, 15])
    (s := mask [347349, 92839, 43695, 436874, 87382, 291956, 480532, 361196]) (by decide)

private theorem seed21 : Prepared (fun b r => odd b (row1 r)) 21 8 83 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (A := table [0, 0, 0, 20, 20, 18, 19, 19])
    (s := mask [1356981, 431783, 174767, 1747594, 1135958, 1459572, 1922384, 631544]) (by decide)

private theorem seed23 : Prepared (fun b r => odd b (row1 r)) 23 8 91 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (A := table [0, 22, 0, 22, 0, 18, 21, 19])
    (s := mask [5461173, 6973862, 699055, 6990474, 349527, 6607344, 7689552, 1714874]) (by decide)

private theorem seed25 : Prepared (fun b r => odd b (row1 r)) 25 8 99 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) (A := table [0, 0, 0, 24, 0, 22, 23, 23])
    (s := mask [22369493, 11184743, 2799791, 27961994, 1426775, 21829104, 30758224, 25594604]) (by decide)

private theorem seed27 : Prepared (fun b r => odd b (row1 r)) 27 8 107 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (A := table [0, 0, 0, 26, 0, 24, 25, 25])
    (s := mask [89470157, 44673643, 11184815, 111848074, 12932439, 85411312, 123032912, 118710520]) (by decide)

private theorem seed29 : Prepared (fun b r => odd b (row1 r)) 29 8 115 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (A := table [0, 0, 0, 28, 0, 26, 27, 27])
    (s := mask [357913813, 178940587, 44753583, 447392394, 24319437, 341136880, 492131664, 491809004]) (by decide)

private theorem seed31 : Prepared (fun b r => odd b (row1 r)) 31 8 123 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]) (A := table [0, 30, 29, 30, 0, 28, 29, 29])
    (s := mask [1288490189, 1722460842, 1714072238, 1789569674, 89480397, 1364546932, 1968526672, 1691126446]) (by decide)

private theorem large (a : Nat) (ha : 16 ≤ a) (ha' : a < 32) (k : Nat) :
    let b := a+8*(2*k)
    ∃ x, x.length = size8 b ∧ EnoughByAnswer (times b 8 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have opts : a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 ∨ a=30 ∨ a=31 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem upper8 (b : Nat) (hb : 8<b) :
    ∃ x, x.length = size8 b ∧ EnoughByAnswer (times b 8 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  by_cases h : b < 16
  · have opts : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact case8_9
    · exact case8_10
    · exact case8_11
    · exact case8_12
    · exact case8_13
    · exact case8_14
    · exact case8_15
  generalize ha : 16+(b-16)%16 = a
  generalize hk : (b-16)/16 = k
  have he : b = a+8*(2*k) := by omega
  have ge : 16 ≤ a := by omega
  have lt : a < 32 := by omega
  clear ha hk
  subst b
  exact large a ge lt k

#print axioms upper8
end Seed
