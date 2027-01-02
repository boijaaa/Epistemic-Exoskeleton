import Transfer
/- One-state proof from v0.15 Low.lean, lines 8–46. -/
namespace AllBases
open Multiplication

theorem one_state {b : Nat} (hb : 2 ≤ b) (M : Machine (Fin 1) (Fin b) (Fin b)) :
    Shortest (EnoughByAnswer M ⟨0,by decide⟩) b := by
  let z : Fin 1 := ⟨0,by decide⟩
  have fin (r : Fin 1) : r = z := Fin.ext (by change r.val = 0; omega)
  have eq (N : Machine (Fin 1) (Fin b) (Fin b)) (w : List (Fin b)) :
      answer N z w = answer M z w ↔ ∀ i ∈ w, N.out z i = M.out z i := by
    induction w with
    | nil => simp [answer]
    | cons x xs ih => rw [answer,answer,fin (N.next z x),fin (M.next z x)]
                      simp [ih]
  refine ⟨?_,digits b,digits_length b,?_⟩
  · intro w h
    apply Nat.le_trans (Nat.le_of_eq (digits_length b).symm)
    apply length_le_of_subset _ _ (digits_nodup b)
    intro p _
    apply Classical.byContradiction
    intro miss
    let v : Fin b := if (M.out z p).val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have diff : v ≠ M.out z p := by
      intro e
      have t := congrArg Fin.val e
      unfold v at t; split at t <;> simp at t <;> omega
    let N : Machine (Fin 1) (Fin b) (Fin b) :=
      ⟨M.next,fun r q => if q=p then v else M.out r q⟩
    have good : answer N z w = answer M z w := (eq N w).mpr fun i hi =>
      if_neg (fun e => miss ((show i=p from e) ▸ hi))
    have e := (eq N [p]).mp (h N good [p]) p (by simp)
    exact diff (by simpa [N] using e)
  · intro N h w
    exact (eq N w).mpr fun i _ => (eq N _).mp h i (mem_digits _ _)

def simple (b m : Nat) (hb : 2≤b) : Machine (Fin 1) (Fin b) (Fin b) :=
  ⟨fun _ _ => ⟨0,by decide⟩,fun _ p => ⟨m*p.val%b,Nat.mod_lt _ (by omega)⟩⟩

theorem times01 (b m : Nat) (hb : 2 ≤ b) (_hm : m ≤ 1) :
    Shortest (EnoughByAnswer (simple b m hb) ⟨0,by decide⟩) b := one_state hb _

/-- Use the one-state convention for multipliers zero and one. -/
def sufficient (b m : Nat) (hb : 2 ≤ b) : List (Fin b) → Prop :=
  if hm : 2 ≤ m then EnoughByAnswer (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩
  else EnoughByAnswer (simple b m hb) ⟨0,by decide⟩

def byPower (b m : Nat) (hb : 2 ≤ b) :=
  if hm : 2 ≤ m then Transfer.exactLength b m hb hm else b

theorem all_multipliers (b m : Nat) (hb : 2 ≤ b) :
    Shortest (sufficient b m hb) (byPower b m hb) := by
  by_cases hm : 2 ≤ m
  · rw [sufficient,dif_pos hm,byPower,dif_pos hm]
    exact Transfer.exact_correct b m hb hm
  rw [sufficient,dif_neg hm,byPower,dif_neg hm]
  exact times01 b m hb (by omega)
#print axioms all_multipliers
end AllBases
