import Exists
namespace Multiply

def copies (X : List (Fin 2)) : Nat → List (Fin 2)
| 0 => []
| n+1 => X ++ copies X n

theorem copies_add (X : List (Fin 2)) (n d : Nat) :
    copies X (n+d) = copies X n ++ copies X d := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,copies,ih,List.append_assoc]

theorem endAt_append (M : Machine 2 3) (s : Fin 3) (w z : List (Fin 2)) :
    endAt M s (w++z) = endAt M (endAt M s w) z := by
  induction w generalizing s with
  | nil => rfl
  | cons x _ ih => exact ih (M.step s x)

/-- All 27 endomaps of three states have entered a cycle after two
    steps, and the cycle length divides six. -/
private theorem threeMap (f : Fin 3 → Fin 3) (s : Fin 3) :
    f (f (f (f (f (f (f (f s))))))) = f (f s) := by
  let tab := fun (a b c i : Fin 3) => if i=0 then a else if i=1 then b else c
  have all : ∀ a b c s : Fin 3, let g := tab a b c
      g (g (g (g (g (g (g (g s))))))) = g (g s) := by
    unfold tab; decide
  have eq : tab (f 0) (f 1) (f 2) = f := by
    funext i
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl|rfl|rfl <;> rfl
  have p := all (f 0) (f 1) (f 2) s
  rw [eq] at p
  exact p

theorem periodic3 (M : Machine 2 3) (s : Fin 3) (X : List (Fin 2))
    (n : Nat) (hn : 2 ≤ n) :
    endAt M s (copies X (n+6)) = endAt M s (copies X n) := by
  have base : endAt M s (copies X 8) = endAt M s (copies X 2) := by
    simp only [copies,endAt_append,endAt]
    exact threeMap (fun t => endAt M t X) s
  have hi : n+6=8+(n-2) := by omega
  have lo : n=2+(n-2) := by omega
  rw [hi,copies_add,endAt_append,base,←endAt_append,←copies_add,←lo]

#print axioms copies_add
#print axioms endAt_append
#print axioms periodic3
end Multiply
