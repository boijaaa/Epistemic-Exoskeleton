import EvenAll

/-! Remaining small even bases of §6.  The same strict weight test as
    for the long strips, with finite matrices instead of affine rays. -/
namespace Wide
open Rigid Multiplication

private def clean : List Nat → Bool
  | [] => true
  | a::l => !(l.contains a) && clean l

private theorem nodup {l : List Nat} (h : clean l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [clean] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

private def table (W : List (List Int)) (r p : Nat) := (W.getD r []).getD p 0

private def verify (b m : Nat) (W : List (List Int)) : Bool :=
  allBelow m fun r => (ev b r 0 == []) && allBelow b fun p =>
    let g := ev b r p
    (clean g && (g.isEmpty || g.contains p)) &&
    (g.all (fun q => decide (q < b) && (ev b r q == g))) &&
    (g.isEmpty || allBelow m (fun t => t == r || decide (isum (table W r) g < isum (table W t) g)))

private theorem verified {b m : Nat} {W : List (List Int)}
    (h : verify b m W = true) : Valid ev b m := by
  apply dual (table W)
  intro r hr
  have z := allBelow_iff.mp h _ hr
  rw [Bool.and_eq_true] at z
  refine ⟨beq_iff_eq.mp z.1,?_⟩
  intro p hp
  have u := allBelow_iff.mp z.2 p hp
  simp only [Bool.and_eq_true,Bool.or_eq_true] at u
  obtain ⟨⟨⟨hn,hm⟩,hq⟩,hc⟩ := u
  refine ⟨⟨nodup hn,by simpa using hm,?_⟩, ?_⟩
  · intro q hq'
    simpa using (List.all_eq_true.mp hq q hq')
  · intro e t ht ne
    have c := hc.resolve_left (by simpa using e)
    simpa [ne] using allBelow_iff.mp c t ht

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

private def w10 : List (List Int) := [
  [0, 70, 2330, 50, 1310, 10, 1210, 0, 1100, 400],
  [0, 150, 2270, 110, 1220, 50, 1140, 20, 1050, 370],
  [0, 1450, 10, 1380, 0, 1270, 0, 1160, 30, 80],
  [0, 1220, 230, 1160, 160, 1080, 100, 1030, 30, 320],
  [0, 1550, 150, 1230, 100, 1130, 60, 1060, 10, 10],
  [0, 1540, 80, 1310, 50, 1190, 30, 1100, 0, 30],
  [0, 1500, 0, 1390, 10, 1280, 10, 1180, 10, 60],
  [0, 0, 1460, 0, 1380, 420, 1290, 450, 1570, 0],
  [0, 10, 2330, 10, 1370, 0, 1280, 10, 1150, 420]]

private theorem check10 : verify 10 9 w10 = true := by decide

private def w12 : List (List Int) := [
  [0, 140, 3610, 100, 2050, 50, 1940, 10, 1840, 0, 1690, 630],
  [0, 270, 3490, 210, 1910, 140, 1820, 80, 1740, 50, 1610, 570],
  [0, 2250, 30, 2160, 10, 2040, 0, 1900, 0, 1790, 70, 120],
  [0, 1940, 330, 1860, 250, 1770, 180, 1690, 120, 1640, 10, 500],
  [0, 2430, 250, 1930, 190, 1820, 140, 1720, 100, 1650, 10, 10],
  [0, 2420, 160, 2030, 120, 1900, 90, 1780, 70, 1690, 0, 30],
  [0, 2300, 0, 2190, 0, 2070, 10, 1940, 10, 1820, 50, 100],
  [0, 0, 2280, 0, 2190, 0, 2090, 650, 1980, 680, 2450, 0],
  [0, 60, 3610, 40, 2130, 10, 2030, 0, 1910, 10, 1740, 650],
  [0, 2360, 10, 2180, 10, 2060, 40, 1930, 60, 1800, 10, 80],
  [0, 10, 3600, 10, 2180, 10, 2080, 10, 1970, 10, 1780, 660]]

private theorem check12 : verify 12 11 w12 = true := by decide

private def w14 : List (List Int) := [
  [0, 220, 4770, 160, 2730, 100, 2600, 70, 2490, 10, 2390, 0, 2220, 810],
  [0, 410, 4570, 330, 2530, 250, 2420, 200, 2330, 120, 2250, 90, 2100, 710],
  [0, 2980, 80, 2870, 40, 2740, 10, 2610, 0, 2450, 0, 2340, 90, 140],
  [0, 2520, 530, 2420, 430, 2320, 340, 2250, 270, 2150, 210, 2100, 80, 620],
  [0, 3200, 360, 2580, 280, 2460, 210, 2370, 160, 2250, 120, 2180, 10, 10],
  [0, 3190, 250, 2700, 190, 2560, 140, 2450, 110, 2310, 90, 2220, 0, 30],
  [0, 3060, 0, 2950, 0, 2820, 0, 2700, 10, 2530, 10, 2390, 70, 120],
  [0, 0, 3060, 0, 2950, 0, 2830, 0, 2710, 830, 2580, 880, 3220, 0],
  [0, 120, 4770, 80, 2830, 40, 2710, 30, 2580, 0, 2460, 10, 2270, 830],
  [0, 3130, 60, 2890, 40, 2760, 30, 2640, 60, 2460, 80, 2330, 10, 80],
  [0, 50, 4760, 30, 2900, 10, 2780, 10, 2660, 10, 2520, 10, 2310, 860],
  [0, 3110, 10, 2940, 10, 2810, 20, 2690, 70, 2520, 80, 2370, 10, 100],
  [0, 10, 4760, 10, 2940, 10, 2820, 10, 2700, 10, 2570, 10, 2340, 870]]

private theorem check14 : verify 14 13 w14 = true := by decide

theorem valid_even_small {b m : Nat} (hb : 10 ≤ b) (hi : b < 16) (par : b%2=0)
    (mb : m < b) : Valid ev b m := by
  have main : Valid ev b (b-1) := by
    rcases (show b=10 ∨ b=12 ∨ b=14 by omega) with rfl|rfl|rfl
    · exact verified check10
    · exact verified check12
    · exact verified check14
  exact submatrix main (fun r => r) (fun r _ => by show r < b-1; omega)
    (fun _ _ _ _ h => h)

/-- All even bases with a single-digit multiplier m ≥ 9. -/
theorem valid_even_all {b m : Nat} (hm : 9 ≤ m) (mb : m < b) (par : b%2=0) :
    Valid ev b m := by
  by_cases h : 16 ≤ b
  · exact valid_ev h par (by omega)
  exact valid_even_small (by omega) (by omega) par mb

#print axioms valid_even_small
#print axioms valid_even_all
end Wide
