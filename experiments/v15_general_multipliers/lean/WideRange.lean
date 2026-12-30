import Results
import WideGaps

/-! Relate the gap table to the exact minimum of §9. -/
namespace Wide
open Multiplication

theorem range_of_table {lines : Array String} (valid : checkAll lines = true)
    {m b : Nat} (hm : 9 ≤ m) (cap : m ≤ 40) (hb : m < b) :
    let L := Length.minimum b m (by omega)
    Parity.lower b m (Parity.index m) ≤ L ∧ L ≤ upper b m ∧
      upper b m ≤ L + extra b m := by
  obtain ⟨w,len,ok⟩ := all_bases valid hm cap hb
  have hs := Length.correct b m (by omega)
  rw [Length.identifies,dif_pos (show 2 ≤ m by omega),
    Arbitrary.same_as_times _ (by omega : 0 < m) (by omega : m ≤ b)] at hs
  obtain ⟨x,eq,suff⟩ := hs.2
  have lo := (Parity.best (by omega) (by omega) x suff).1
  have hi := hs.1 _ ok
  have endpt := within hm cap hb x suff
  rw [len] at hi
  rw [eq] at lo endpt
  exact ⟨lo,hi,endpt⟩

#print axioms range_of_table
end Wide
