import any_base

open Multiplication

namespace Grading

/-- The coefficient of the product of all distinct letters is additive.
It detects the full product and vanishes on every shorter monomial. -/
theorem exists_top {κ : Type} [DecidableEq κ] (ks : List κ) (hn : ks.Nodup) :
    ∃ (R : Type) (_ : Ring2 R) (g : κ → R) (top : R → Bool),
      (∀ k, g k * g k = 0) ∧ top 0 = false ∧
      (∀ a b, top (a+b) = (top a ^^ top b)) ∧
      top (prod (ks.map g)) = true ∧
      (∀ l : List κ, l.length < ks.length → top (prod (l.map g)) = false) := by
  induction ks with
  | nil =>
    refine ⟨Bool, inferInstance, fun _ => false, id, fun _ => rfl, rfl,
      fun _ _ => rfl, rfl, ?_⟩
    intro l hl
    exact False.elim (Nat.not_lt_zero _ hl)
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hn
    obtain ⟨R, inst, g, top, hg, hz, ha, hp, hs⟩ := ih hks
    let g' : κ → Letter R := fun x => if x = k then ⟨0, 1⟩ else ⟨g x, 0⟩
    have g'k : g' k = ⟨0, 1⟩ := if_pos rfl
    have g'x : ∀ x, x ≠ k → g' x = ⟨g x, 0⟩ := fun x hx => if_neg hx
    have hsq : ∀ x, g' x * g' x = 0 := by
      intro x
      by_cases hx : x = k
      · rw [hx, g'k]
        exact Letter.ext (mul_zero 0) (by
          show (0 : R) * 1 + 1 * 0 = 0
          rw [zero_mul, mul_zero, add_zero])
      · rw [g'x x hx]
        exact Letter.ext (hg x) (by
          show g x * 0 + 0 * g x = 0
          rw [zero_mul, mul_zero, add_zero])
    have absent : ∀ l : List κ, k ∉ l → prod (l.map g') = ⟨prod (l.map g), 0⟩ := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x l h =>
        intro hl
        simp only [List.mem_cons, not_or] at hl
        simp only [List.map_cons, prod]
        rw [h hl.2, g'x x (Ne.symm hl.1)]
        exact Letter.ext rfl (by
          show g x * 0 + 0 * prod (l.map g) = 0
          rw [zero_mul, mul_zero, add_zero])
    have head (l : List κ) (h : k ∉ l) :
        (prod ((k :: l).map g')).b = prod (l.map g) := by
      simp only [List.map_cons, prod]
      rw [absent l h, g'k]
      show (0 : R) * 0 + 1 * prod (l.map g) = _
      rw [zero_mul, zero_add, one_mul]
    refine ⟨Letter R, inferInstance, g', fun z => top z.b, hsq, hz,
      fun a b => ha a.b b.b, ?_, ?_⟩
    · change top (prod ((k :: ks).map g')).b = true
      rw [head ks hk]
      exact hp
    · intro l hl
      change top (prod (l.map g')).b = false
      by_cases h : k ∈ l
      · have hl' := (List.perm_cons_erase h).length_eq
        rw [prod_perm ((List.perm_cons_erase h).map g')]
        by_cases h' : k ∈ l.erase k
        · obtain ⟨z, he⟩ := prod_mem g' (l.erase k) k h'
          rw [List.map_cons, prod, he, ← Ring2.mul_assoc, hsq, zero_mul]
          exact hz
        · rw [head (l.erase k) h']
          apply hs
          simp only [List.length_cons] at hl hl'
          omega
      · rw [absent l h]
        exact hz

end Grading
