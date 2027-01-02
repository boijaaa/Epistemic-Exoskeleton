import BinaryTables
namespace Multiply.Binary
/-- Binary multiplication by three. Input is written least-significant bit first. -/
def w19 : W := [1,0,1,0,0,0,1,1,1,0,0,0,1,1,1,1,0,1,0]
private theorem test19 : every (fun N => equivalent N || decide (3 ≤ gap T N 0 0 w19)) = true := by
  native_decide
theorem good19 : robust T 0 w19 1 := by
  intro y l a N d
  have q := sound _ test19 N
  simp only [Bool.or_eq_true,decide_eq_true_eq] at q
  rcases q with h|h
  · exact correct N h
  · have z := triangle (run N 0 w19) (run T 0 w19) y (by rw [len,l]) (by rw [len,l])
    unfold gap at h
    omega
#print axioms good19
end Multiply.Binary
