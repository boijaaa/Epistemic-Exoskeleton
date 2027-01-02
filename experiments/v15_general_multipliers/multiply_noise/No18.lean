import WideLower
namespace Multiply
namespace BinaryObstruction

abbrev W := List (Fin 2)
abbrev R := Fin 3 × Fin 2
def T : Machine 2 3 := machine (by decide) (by decide)

/-- Generate only words whose visits do not exceed the remaining quotas. -/
def words : Nat → Fin 3 → (R → Nat) → List W
| 0, _, _ => [[]]
| n+1, c, p => [0,1].bind fun x =>
    if p (c,x) = 0 then [] else
      (words n (T.step c x) (fun r => if r=(c,x) then p r-1 else p r)).map (List.cons x)

theorem complete (w : W) (c : Fin 3) (p : R → Nat)
    (good : ∀ r : R, (trace T c w).count r ≤ p r) : w ∈ words w.length c p := by
  induction w generalizing c p with
  | nil => simp [words]
  | cons x w ih =>
    rw [List.length_cons,words]
    have ex : x ∈ ([0,1] : W) := by simp;omega
    refine List.mem_bind.mpr ⟨x,ex,?_⟩
    have pos : p (c,x) ≠ 0 := by
      have s := good (c,x)
      rw [trace,List.count_cons_self] at s
      omega
    rw [if_neg pos]
    refine List.mem_map.mpr ⟨w,ih _ _ ?_,rfl⟩
    intro r
    have s := good r
    rw [trace] at s
    by_cases h : r=(c,x)
    · subst r;rw [List.count_cons_self] at s;simp;omega
    · rw [List.count_cons_of_ne h] at s;simpa [h] using s

private def balancedWords := words 18 0 (fun _ => 3)
theorem balancedCount : balancedWords.length = 2000 := by native_decide

/-- Row order is (0,0), (0,1), (1,0), (1,1), (2,0), (2,1). -/
private def tab {α : Type} (a b c d e f : α) (s : Fin 3) (x : Fin 2) : α :=
  if s=0 then (if x=0 then a else b)
  else if s=1 then (if x=0 then c else d)
  else if x=0 then e else f

def makeTest (a b c d e f : Fin 2) (g h i j k l : Fin 3) (w : W) :
    Machine 2 3 × W := (⟨tab a b c d e f, tab g h i j k l⟩,w)

/-- A finite cover by alternative machines paired with separating inputs.
    All words are listed in processing order, lowest digit first. -/
private def tests : List (Machine 2 3 × W) := [
  makeTest 0 1 1 0 0 1 0 1 0 2 1 0 [1,1,1,0,0],
  makeTest 0 1 1 0 0 1 1 1 0 2 1 2 [0,0,0,0,0],
  makeTest 1 0 0 1 0 1 1 2 1 0 0 2 [0,0,0,0,0],
  makeTest 1 0 0 1 0 1 1 2 0 0 0 2 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 2 0 2 1 0 [0,0,0,0,0],
  makeTest 0 1 0 1 1 0 1 2 2 1 0 1 [0,0,0,0,0],
  makeTest 0 1 1 0 0 1 0 1 2 2 1 2 [0,1,0,0,0],
  makeTest 0 1 1 0 0 1 1 0 2 0 2 1 [0,0,0,0,0],
  makeTest 0 1 1 0 1 1 1 1 0 2 0 0 [0,0,0,0,0],
  makeTest 0 1 1 1 1 0 1 0 0 2 1 0 [0,0,0,0,0],
  makeTest 0 1 0 0 1 0 0 1 2 0 0 0 [0,0,0,1,0],
  makeTest 0 1 1 1 0 0 1 1 0 2 1 0 [0,0,0,0,0],
  makeTest 0 1 1 0 1 1 1 1 0 2 1 0 [0,0,0,0,0],
  makeTest 1 1 0 1 0 0 1 0 1 2 0 1 [0,0,0,0,0],
  makeTest 0 1 1 0 0 1 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 1 0 1 1 0 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 1 0 1 1 0 1 1 2 2 1 0 [0,0,0,0,0],
  makeTest 0 1 0 0 1 1 0 1 2 2 0 0 [0,0,0,1,0],
  makeTest 0 1 1 1 0 0 1 2 0 2 2 0 [0,0,0,0,0],
  makeTest 0 1 1 0 0 1 1 0 2 0 0 1 [0,0,0,0,0],
  makeTest 0 1 0 0 1 1 0 1 2 2 1 0 [0,0,0,1,0],
  makeTest 0 1 0 0 1 0 0 1 2 0 1 0 [0,0,0,1,0],
  makeTest 1 1 0 1 0 0 1 1 1 2 0 0 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 0 0 2 1 0 [0,0,0,0,0],
  makeTest 0 1 1 1 1 0 1 0 0 2 0 0 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 2 0 1 2 0 [0,0,0,0,0],
  makeTest 0 0 1 1 0 1 1 1 2 2 2 0 [0,0,0,0,0],
  makeTest 0 1 0 0 1 1 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 1 0 0 1 1 0 1 2 2 2 0 [0,0,0,1,0],
  makeTest 1 1 0 0 0 1 1 2 2 2 1 0 [0,0,0,0,0],
  makeTest 0 1 0 1 1 0 1 2 2 1 0 0 [0,0,0,0,0],
  makeTest 0 0 0 1 1 0 1 1 2 2 0 1 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 0 1 2 2 1 0 [0,0,0,1,1],
  makeTest 1 1 0 0 0 1 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 0 0 1 1 1 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 1 1 0 0 0 1 1 2 0 0 0 [0,0,0,0,0],
  makeTest 1 1 0 0 0 1 1 1 0 2 2 0 [0,0,0,0,0],
  makeTest 1 1 0 1 1 0 1 2 0 1 1 1 [0,0,0,0,0],
  makeTest 1 1 0 0 1 1 1 1 2 2 1 0 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 1 1 2 2 0 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 1 0 2 2 1 [0,0,0,0,0],
  makeTest 1 1 0 0 0 1 1 1 0 2 0 2 [0,0,0,0,0],
  makeTest 1 1 0 0 0 1 0 1 2 2 1 0 [0,0,0,0,0],
  makeTest 0 1 0 1 1 0 0 1 2 2 1 0 [0,0,0,1,0],
  makeTest 0 1 0 0 1 1 0 1 2 0 1 2 [0,0,0,1,0],
  makeTest 1 1 0 0 0 1 0 1 1 2 2 0 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 0 1 1 2 1 0 [0,0,0,1,1],
  makeTest 1 1 0 1 0 0 1 2 2 0 1 1 [0,0,0,0,0],
  makeTest 1 1 0 0 0 1 1 1 2 2 1 0 [0,0,0,0,0],
  makeTest 0 0 0 1 1 1 1 1 2 2 1 0 [0,0,0,0,0],
  makeTest 1 1 0 1 0 0 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 0 0 1 1 0 1 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 1 1 0 1 0 0 1 1 0 2 1 0 [0,0,0,0,0],
  makeTest 1 1 0 0 0 1 1 0 0 2 1 1 [0,0,0,0,0],
  makeTest 0 0 0 1 1 1 0 1 2 1 1 0 [0,0,0,0,1],
  makeTest 0 0 1 1 0 1 0 1 2 0 1 1 [0,0,0,0,1],
  makeTest 0 1 0 0 1 1 1 2 0 0 2 1 [0,0,0,1,0],
  makeTest 0 0 1 1 0 1 1 2 0 0 2 1 [0,0,0,0,0],
  makeTest 0 1 1 1 0 0 1 1 2 2 1 0 [0,0,0,0,0],
  makeTest 0 1 0 0 1 1 1 1 2 2 1 0 [0,0,0,0,0],
  makeTest 1 0 0 1 0 1 1 1 2 2 0 0 [0,0,0,0,0],
  makeTest 1 0 0 1 0 0 1 1 1 2 0 1 [0,0,0,0,0],
  makeTest 0 0 0 1 1 1 1 1 0 2 2 1 [0,0,0,0,1],
  makeTest 0 0 0 1 1 1 1 1 0 2 2 0 [0,0,0,0,1],
  makeTest 0 1 1 1 0 0 1 0 0 2 1 2 [0,0,0,0,0],
  makeTest 0 0 1 1 1 1 0 1 2 0 1 2 [0,0,0,0,1],
  makeTest 0 1 1 1 0 0 0 1 1 2 2 0 [0,0,0,1,1],
  makeTest 0 1 0 0 1 1 1 2 2 0 0 1 [0,0,0,0,0],
  makeTest 1 1 0 0 0 1 1 1 0 2 1 1 [0,0,0,0,0],
  makeTest 0 0 1 1 0 0 1 1 0 2 1 1 [0,0,0,0,0],
  makeTest 0 0 0 1 1 1 0 1 2 2 1 0 [0,0,0,0,1]]

def close (w : W) (d : Machine 2 3 × W) : Bool :=
  decide (distance (run T 0 w) (run d.1 0 w) ≤ 2 ∧ run d.1 0 d.2 ≠ run T 0 d.2)

private theorem cover : (balancedWords.all fun w => tests.any (close w)) = true := by
  native_decide

end BinaryObstruction

open BinaryObstruction
theorem no18 (w : List (Fin 2)) (hw : w.length=18) :
    ¬ robust (machine (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)) 0 w 1 := by
  intro h
  have ok : w ∈ balancedWords := by
    have q := complete w 0 (fun _ => 3) (fun ⟨c,x⟩ =>
      Nat.le_of_eq (wideTight (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) w 1 h hw c x))
    rw [hw] at q
    exact q
  have ex : tests.any (close w) = true := List.all_eq_true.mp cover w ok
  obtain ⟨⟨N,z⟩,_,a⟩ := List.any_eq_true.mp ex
  unfold close at a
  obtain ⟨a,d⟩ := of_decide_eq_true a
  obtain ⟨y,l,u,v⟩ := mid (run T 0 w) (run N 0 w) 1 (by simp [len]) a
  exact d (h y (l.trans (len T w 0)) u N v z)
#print axioms no18
end Multiply
