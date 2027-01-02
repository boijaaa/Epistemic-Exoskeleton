import BinaryTables
namespace Multiply.Binary

/-- All length-19 examples in processing order. -/
def winners : List W := [
  [1,0,1,0,0,0,1,1,1,0,0,0,1,1,1,1,0,1,0],
  [1,0,1,0,0,0,1,1,1,0,1,0,0,0,1,1,1,1,0],
  [1,0,1,0,0,0,1,1,1,0,1,1,1,0,0,0,1,1,0],
  [1,0,1,0,0,0,1,1,1,1,0,0,0,1,1,1,0,1,0],
  [1,0,1,0,0,0,1,1,1,1,0,1,1,0,0,0,1,1,0],
  [1,0,1,0,0,1,1,1,0,0,0,0,1,1,1,0,1,1,0],
  [1,0,1,0,0,1,1,1,0,0,0,0,1,1,1,1,0,1,0],
  [1,0,1,0,0,1,1,1,0,1,0,0,0,0,1,1,1,1,0],
  [1,0,1,0,0,1,1,1,0,1,1,1,0,0,0,0,1,1,0],
  [1,0,1,0,0,1,1,1,1,0,0,0,0,1,1,1,0,1,0],
  [1,0,1,0,0,1,1,1,1,0,1,1,0,0,0,0,1,1,0],
  [1,0,1,1,1,0,0,0,0,1,0,0,1,1,1,0,1,1,0],
  [1,0,1,1,1,0,0,0,0,1,0,0,1,1,1,1,0,1,0],
  [1,0,1,1,1,0,0,0,1,0,0,0,1,1,1,1,0,1,0],
  [1,0,1,1,1,0,1,0,0,0,0,1,0,0,1,1,1,1,0],
  [1,0,1,1,1,0,1,1,1,0,0,0,0,1,0,0,1,1,0],
  [1,0,1,1,1,1,0,0,0,0,1,0,0,1,1,1,0,1,0],
  [1,0,1,1,1,1,0,1,1,0,0,0,0,1,0,0,1,1,0],
  [1,0,1,1,1,1,0,1,1,0,0,0,1,0,0,0,1,1,0]]

theorem distinctWinners : winners.length = 19 ∧ winners.Nodup := by native_decide
private theorem verify : (winners.all fun w =>
    decide (w.length=19) && every (fun N => equivalent N || decide (3 ≤ gap T N 0 0 w))) = true := by
  native_decide

theorem winnerSound (w : W) (h : w ∈ winners) : w.length = 19 ∧ robust T 0 w 1 := by
  have ok := List.all_eq_true.mp verify w h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1, ?_⟩
  intro y l a N d
  have q := sound _ ok.2 N
  simp only [Bool.or_eq_true,decide_eq_true_eq] at q
  rcases q with e|g
  · exact correct N e
  · have z := triangle (run N 0 w) (run T 0 w) y (by rw [len,l]) (by rw [len,l])
    unfold gap at g
    omega
#print axioms winnerSound
end Multiply.Binary
