import Insert
import Start
import RigidProof
import Small7

namespace Seed
open Strip Rigid Multiplication

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def size7 (b : Nat) := (21*b+1)/2+1

private def row0 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | _ => 7

private theorem in0 (r : Nat) (hr : r<7) : row0 r < 10 := by
  unfold row0; split <;> omega
private theorem mono0 (r j : Nat) (hr : r<7) (hj : j<7) (h : row0 r = row0 j) :
    r = j := by
  have chk : allBelow 7 (fun x => allBelow 7 (fun y =>
      decide (row0 x = row0 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use0 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 0)
    (hs : Prepared (fun b r => even b (row0 r)) a 7 G)
    (len : 1+2*7*a-G = size7 a) (k : Nat) :
    let b := a+7*(2*k)
    ∃ x, x.length = size7 b ∧ EnoughByAnswer (times b 7 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_even (b := a+7*(2*k)) (by omega) (by omega))
    row0 in0 mono0
  have g := Strip.restrict (even_grows w) row0 in0
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size7] at len ⊢
  omega

private theorem seed16 : Prepared (fun b r => even b (row0 r)) 16 7 56 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) (A := table [2, 2, 0, 0, 1, 3, 14])
    (s := mask [26798, 35502, 46289, 13525, 42410, 23784, 58026]) (by decide)

private theorem seed18 : Prepared (fun b r => even b (row0 r)) 18 7 63 :=
  parts (D := table [1, 9, 0, 6, 11, 10, 15, 13, 14, 7, 16, 3, 8, 2, 17, 4, 12, 5]) (A := table [4, 2, 3, 0, 0, 0, 16])
    (s := mask [43706, 43694, 87388, 43723, 87397, 116081, 232106]) (by decide)

private theorem seed20 : Prepared (fun b r => even b (row0 r)) 20 7 70 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) (A := table [2, 2, 0, 19, 1, 3, 18])
    (s := mask [174766, 568038, 619605, 865492, 632490, 844124, 928426]) (by decide)

private theorem seed22 : Prepared (fun b r => even b (row0 r)) 22 7 77 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]) (A := table [2, 2, 0, 21, 1, 3, 20])
    (s := mask [778414, 2275558, 349651, 3462356, 2533802, 3837020, 3713706]) (by decide)

private theorem seed24 : Prepared (fun b r => even b (row0 r)) 24 7 84 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (A := table [4, 2, 3, 23, 1, 1, 22])
    (s := mask [2796218, 10005166, 9786840, 13972180, 11119270, 13543510, 14854826]) (by decide)

private theorem seed26 : Prepared (fun b r => even b (row0 r)) 26 7 91 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (A := table [4, 2, 3, 25, 1, 1, 24])
    (s := mask [11184826, 40264366, 39146844, 53826772, 44721834, 54175942, 59419306]) (by decide)

private theorem seed28 : Prepared (fun b r => even b (row0 r)) 28 7 98 :=
  parts (D := table [26, 19, 25, 8, 1, 24, 3, 10, 9, 27, 14, 2, 21, 13, 23, 15, 20, 5, 6, 11, 18, 22, 12, 16, 4, 0, 7, 17]) (A := table [4, 2, 5, 0, 1, 1, 26])
    (s := mask [186884794, 44739246, 158650740, 44870315, 89478490, 96827506, 204122798]) (by decide)

private def row1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 7
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | _ => 6

private theorem in1 (r : Nat) (hr : r<7) : row1 r < 10 := by
  unfold row1; split <;> omega
private theorem mono1 (r j : Nat) (hr : r<7) (hj : j<7) (h : row1 r = row1 j) :
    r = j := by
  have chk : allBelow 7 (fun x => allBelow 7 (fun y =>
      decide (row1 x = row1 y → x = y))) = true := by decide
  exact of_decide_eq_true (allBelow_iff.mp (allBelow_iff.mp chk r hr) j hj) h

private theorem use1 {a G : Nat} (w : 16 ≤ a) (h : a%2 = 1)
    (hs : Prepared (fun b r => odd b (row1 r)) a 7 G)
    (len : 1+2*7*a-G = size7 a) (k : Nat) :
    let b := a+7*(2*k)
    ∃ x, x.length = size7 b ∧ EnoughByAnswer (times b 7 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have valid := submatrix (valid_odd (b := a+7*(2*k)) (by omega) (by omega))
    row1 in1 mono1
  have g := Strip.restrict (odd_grows w) row1 in1
  obtain ⟨x,hx,ok⟩ := series (by decide) (by omega) w hs g k valid
  refine ⟨x,?_,ok⟩
  dsimp [size7] at len ⊢
  omega

private theorem seed17 : Prepared (fun b r => odd b (row1 r)) 17 7 59 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]) (A := table [0, 0, 0, 10, 16, 14, 15])
    (s := mask [86741, 27287, 10927, 44682, 71004, 91252, 120144]) (by decide)

private theorem seed19 : Prepared (fun b r => odd b (row1 r)) 19 7 66 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]) (A := table [0, 0, 0, 6, 18, 16, 17])
    (s := mask [341173, 108199, 43695, 174794, 312668, 492016, 480592]) (by decide)

private theorem seed21 : Prepared (fun b r => odd b (row1 r)) 21 7 73 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]) (A := table [0, 0, 0, 20, 20, 16, 19])
    (s := mask [1264821, 682411, 174767, 1747594, 1135958, 1644016, 1922324]) (by decide)

private theorem seed23 : Prepared (fun b r => odd b (row1 r)) 23 7 80 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]) (A := table [0, 0, 0, 22, 22, 20, 21])
    (s := mask [5067477, 2726507, 756455, 6990474, 5002582, 3683576, 7689492]) (by decide)

private theorem seed25 : Prepared (fun b r => odd b (row1 r)) 25 7 87 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]) (A := table [0, 0, 0, 10, 24, 22, 23])
    (s := mask [20141261, 11167339, 2796207, 11185802, 18290012, 32114160, 30758224]) (by decide)

private theorem seed27 : Prepared (fun b r => odd b (row1 r)) 27 7 94 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]) (A := table [0, 0, 0, 26, 26, 24, 25])
    (s := mask [80530637, 40544939, 73575087, 111848074, 72701388, 93442544, 123032912]) (by decide)

private theorem seed29 : Prepared (fun b r => odd b (row1 r)) 29 7 101 :=
  parts (D := table [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]) (A := table [0, 28, 0, 10, 0, 26, 27])
    (s := mask [357913813, 429496746, 295278767, 178957962, 22858957, 479286768, 492131604]) (by decide)

private theorem large (a : Nat) (ha : 16 ≤ a) (ha' : a < 30) (k : Nat) :
    let b := a+7*(2*k)
    ∃ x, x.length = size7 b ∧ EnoughByAnswer (times b 7 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  have opts : a=16 ∨ a=17 ∨ a=18 ∨ a=19 ∨ a=20 ∨ a=21 ∨ a=22 ∨ a=23 ∨ a=24 ∨ a=25 ∨ a=26 ∨ a=27 ∨ a=28 ∨ a=29 := by omega
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

theorem upper7 (b : Nat) (hb : 7<b) :
    ∃ x, x.length = size7 b ∧ EnoughByAnswer (times b 7 (by decide) (by omega)) ⟨0,by decide⟩ x := by
  by_cases h : b < 16
  · have opts : b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact case7_8
    · exact case7_9
    · exact case7_10
    · exact case7_11
    · exact case7_12
    · exact case7_13
    · exact case7_14
    · exact case7_15
  generalize ha : 16+(b-16)%14 = a
  generalize hk : (b-16)/14 = k
  have he : b = a+7*(2*k) := by omega
  have ge : 16 ≤ a := by omega
  have lt : a < 30 := by omega
  clear ha hk
  subst b
  exact large a ge lt k

#print axioms upper7
end Seed
