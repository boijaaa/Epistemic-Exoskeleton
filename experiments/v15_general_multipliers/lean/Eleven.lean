import Examples
import Arbitrary

/-! 11進の全1桁倍率（2〜10）と、12進×10の残り幅。 -/
namespace Eleven
open Multiplication

set_option maxRecDepth 100000

/-- 11進の ×2 の例は 0056789AA019028037046050403020100。 -/
theorem twice : Shortest (EnoughByAnswer (times 11 2 (by decide) (by decide)) ⟨0,by decide⟩) 33 := by
  refine ⟨?_,?_⟩
  · intro w hw
    have h := times_lower_even 11 2 1 (by decide) (by decide) rfl 0 (by decide) w hw
    omega
  · exact Weight.produce (s := 0) (n := 33) (by decide) (N := 97891125108715495173841084079010)
      (gs := [(0,[0,1,2,3,4,5,6,7,8,9,10]), (1,[0]), (1,[1]), (1,[2]),
        (1,[3]), (1,[4]), (1,[5]), (1,[6]), (1,[7]), (1,[8]), (1,[9]), (1,[10])])
      (W := [[0,1,1,1,1,1,1,1,1,1,1],[0,0,0,0,0,0,0,0,0,0,0]]) (by decide)

def length11 : Nat → Nat
  | 2 => 33
  | 3 => 49
  | 4 => 66
  | 5 => 83
  | 6 => 100
  | 7 => 117
  | 8 => 134
  | 9 => 151
  | 10 => 169
  | _ => 0

theorem all_digits (m : Nat) (hm : 2 ≤ m) (hb : m < 11) :
    Shortest (EnoughByAnswer (times 11 m (by omega) (by omega)) ⟨0,by omega⟩) (length11 m) := by
  have h : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact twice
  · exact times3 11 (by decide)
  · exact times4 11 (by decide)
  · exact Examples.shortest11_5
  · exact Examples.shortest11_6
  · exact Examples.shortest11_7
  · exact Examples.shortest11_8
  · exact Examples.shortest11_9
  · exact Examples.shortest11_10

theorem twelve_times_ten :
    ∃ n, Shortest (EnoughByAnswer (times 12 10 (by decide) (by decide)) ⟨0,by decide⟩) n ∧
      (n = 184 ∨ n = 185) := by
  let E := EnoughByAnswer (times 12 10 (by decide) (by decide)) (⟨0,by decide⟩ : Fin 10)
  obtain ⟨n,hn⟩ := Arbitrary.shortest_exists E 185 Examples.upper12_10
  obtain ⟨w,hw,ok⟩ := hn.2
  have low := CarryBounds.lower10 12 (by decide) w ok
  obtain ⟨x,hx,ex⟩ := Examples.upper12_10
  have up := hn.1 x ex
  exact ⟨n,hn,by omega⟩

#print axioms twice
#print axioms all_digits
#print axioms twelve_times_ten
end Eleven
