import Close
noncomputable section
namespace Iut.Grid18
variable (D : InitialThetaData.{0})

/-- Formal specialization at degree 2. No existence at that degree is asserted. -/
theorem three_nodes (h : dimF D = 2) :
    Real.exp (2 * D.qPilot.logQ) =
      Real.exp (finitePart D 0) / 2 - Real.exp (finitePart D 1) + Real.exp (finitePart D 2) / 2 := by
  have he := exact_score D {0,1,2} (by rw [h]; decide)
  have h1 : ({0,1,2}:Finset ℕ).erase 1 = {0,2} := by decide
  have h2 : ({0,1,2}:Finset ℕ).erase 2 = {0,1} := by decide
  norm_num [divisor,h,h1,h2] at he
  linarith only [he]
end Iut.Grid18
end
