import Sound
import Cert
namespace Carry
theorem decimal_exact :
    (∃ w : List (Pair 10), w.length = 600 ∧ robust (add (by decide : 2 ≤ 10)) w 1) ∧
    (∀ w : List (Pair 10), robust (add (by decide : 2 ≤ 10)) w 1 → 600 ≤ w.length) := by
  exact ⟨⟨word,by native_decide,sufficient word cert⟩,decimal_lower⟩
#print axioms decimal_exact
