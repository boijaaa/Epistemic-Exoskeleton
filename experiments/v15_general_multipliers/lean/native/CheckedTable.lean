import WideRange

/-! Optional executable proof for the finite data of §7. This is the
    only step relying on the Lean evaluator (Lean.ofReduceBool). -/
namespace Wide
open Multiplication

private def records := ((include_str "all.txt").splitOn "\n").toArray
private theorem checked : checkAll records = true := by native_decide

theorem through_forty {b m : Nat} (hm : 9 ≤ m) (cap : m ≤ 40) (hb : m < b) :
    ∃ x, x.length = upper b m ∧
      EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ x :=
  all_bases checked hm cap hb

theorem interval {b m : Nat} (hm : 9 ≤ m) (cap : m ≤ 40) (hb : m < b) :
    let L := Length.minimum b m (by omega)
    Parity.lower b m (Parity.index m) ≤ L ∧ L ≤ upper b m ∧
      upper b m ≤ L + extra b m :=
  range_of_table checked hm cap hb

#print axioms through_forty
#print axioms interval
end Wide
