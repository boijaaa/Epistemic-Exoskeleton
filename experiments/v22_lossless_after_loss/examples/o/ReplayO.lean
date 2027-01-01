import R10
/- Evaluator only. The actual action of G4-A T. Assume two copies of the
   very same domain and membership relation, with identical free parameters. -/
namespace ReplayO
open IV IV.Example
abbrev Rel := Bool → Bool → Prop
noncomputable def input (i : Bool) : Bool := (d.pick i).val 0
noncomputable def outputAt (i : Bool) : Bool := ((Mutation.onObj L N) i (d.pick i)).val 0
theorem x0 (i : Bool) : input i = false :=
  congrFun (show (d.pick i).val = fun _ => false from (d.one i).spec) 0
theorem yLabel (i : Bool) : outputAt i = i := congrFun (output i) 0

-- Only the graph on the original constant input is required. It is necessary
-- for the graph on all arguments to be definable.
def Fits {C : Type} (ev : C → Rel → Bool → Bool → Prop)
    (r : Rel) (f : Bool → Bool) (p : C) : Prop :=
  ∀ i y, ev p r (input i) y ↔ y = f i

theorem reject {C : Type} (ev : C → Rel → Bool → Bool → Prop)
    (r : Rel) : ¬ ∃ p, Fits ev r outputAt p := by
  rintro ⟨p,h⟩
  have a := h false false
  have b := h true false
  rw [x0, yLabel] at a b
  have bad : false = true := b.mp (a.mpr rfl)
  cases bad

-- Positive control with the formula x=y.
theorem accept (r : Rel) :
    ∃ p, Fits (fun (_ : Unit) (_ : Rel) (x y : Bool) => x = y) r input p := by
  exact ⟨(),fun _ _ => eq_comm⟩
#print axioms reject
#print axioms accept
end ReplayO
