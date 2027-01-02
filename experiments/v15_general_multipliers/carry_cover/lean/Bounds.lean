import any_base

/-! v0.13 の偶奇別の評価を、すべての基数で使える下界にする。 -/
namespace CarryBounds
open Multiplication

theorem lower5 (b : Nat) (hb : 5 ≤ b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 5 (by decide) hb) ⟨0, by decide⟩ w) :
    (15 * b + 1) / 2 ≤ w.length := by
  have h := times_lower_odd b 5 2 (by decide) hb rfl (by decide) 1 (by omega) w hw
  omega

theorem lower6 (b : Nat) (hb : 6 ≤ b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 6 (by decide) hb) ⟨0, by decide⟩ w) :
    9 * b + 1 ≤ w.length := by
  have h := times_lower_even b 6 3 (by decide) hb rfl 2 (by omega) w hw
  omega

theorem lower7 (b : Nat) (hb : 7 ≤ b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 7 (by decide) hb) ⟨0, by decide⟩ w) :
    (21 * b + 1) / 2 + 1 ≤ w.length := by
  have h := times_lower_odd b 7 3 (by decide) hb rfl (by decide) 2 (by omega) w hw
  omega

theorem lower8 (b : Nat) (hb : 8 ≤ b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 8 (by decide) hb) ⟨0, by decide⟩ w) :
    12 * b + 2 ≤ w.length := by
  have h := times_lower_even b 8 4 (by decide) hb rfl 2 (by omega) w hw
  omega

theorem lower9 (b : Nat) (hb : 9 ≤ b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 9 (by decide) hb) ⟨0, by decide⟩ w) :
    27 * b / 2 + 3 ≤ w.length := by
  have h := times_lower_odd b 9 4 (by decide) hb rfl (by decide) 2 (by omega) w hw
  omega

theorem lower10 (b : Nat) (hb : 10 ≤ b) (w : List (Fin b))
    (hw : EnoughByAnswer (times b 10 (by decide) hb) ⟨0, by decide⟩ w) :
    15 * b + 4 ≤ w.length := by
  have h := times_lower_even b 10 5 (by decide) hb rfl 3 (by omega) w hw
  omega

#print axioms lower5
#print axioms lower6
#print axioms lower7
#print axioms lower8
#print axioms lower9
#print axioms lower10
end CarryBounds
