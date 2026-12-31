import Pole
import Arch
noncomputable section
namespace Iut.Pole19
open NumberField Arakelov Grid18 Arch19 Source17 Scope17
open scoped Classical
variable {D : InitialThetaData.{0}} (z : Model D)

/-- Common local order on a logarithmic scale. It need not be the order
    of a global element, so we never choose a gcd generator. -/
def commonAt (w : FinitePlace D.F) : ℝ :=
  min (-Real.log (w (num z 0))) (-Real.log (w (denom z)))

def content := ∑ᶠ w, commonAt z w

theorem min_shift (n : ℕ) (w : FinitePlace D.F) :
    min (-Real.log (w (num z n))) (-Real.log (w (denom z))) =
      -Real.log (w (denom z)) - max (Real.log (w D.E.j)) 0 := by
  have hx : 0 < w (D.E.j - n) := FinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < w (denom z) := FinitePlace.pos_iff.mpr z.nz
  rw [num_formula,map_mul,Real.log_mul hx.ne' hy.ne',← integral_shift w D.E.j n]
  rcases le_total 0 (Real.log (w (D.E.j - n))) with h|h
  · rw [min_eq_left (by linarith only [h]),max_eq_left h]; ring
  · rw [min_eq_right (by linarith only [h]),max_eq_right h]; ring

theorem common_shift (n : ℕ) (w : FinitePlace D.F) :
    min (-Real.log (w (num z n))) (-Real.log (w (denom z))) = commonAt z w :=
  (min_shift z n w).trans (min_shift z 0 w).symm

theorem nonnegative (w : FinitePlace D.F) : 0 ≤ commonAt z w := by
  apply le_min
  · apply neg_nonneg.mpr
    refine Real.log_nonpos (FinitePlace.pos_iff.mpr (num_ne z 0)).le ?_
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _
  · apply neg_nonneg.mpr
    refine Real.log_nonpos (FinitePlace.pos_iff.mpr z.nz).le ?_
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _

theorem positive_read (n : ℕ) (w : FinitePlace D.F) :
    max (outside D n w) 0 = max (-Real.log (w (D.E.j - n))) 0 := by
  rw [outside]
  split_ifs with h
  · have ha := translated_norm D n w h
    rw [FinitePlace.norm_embedding_eq] at ha
    have hb : 1 < w (D.E.j - n) := by
      rw [ha]
      exact (one_lt_inv₀ (D.tateParam w h).norm_q_pos).mpr (D.tateParam w h).norm_lt_one
    rw [max_eq_right (neg_nonpos.mpr (Real.log_nonneg hb.le)),max_self]
  · rfl

theorem local_num (n : ℕ) (w : FinitePlace D.F) :
    -Real.log (w (num z n)) = max (outside D n w) 0 + commonAt z w := by
  have hx : 0 < w (D.E.j - n) := FinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < w (denom z) := FinitePlace.pos_iff.mpr z.nz
  rw [positive_read, ← common_shift z n w, num_formula, map_mul,Real.log_mul hx.ne' hy.ne']
  rcases le_total 0 (Real.log (w (D.E.j - n))) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h), min_eq_left (by linarith only [h]), zero_add]
  · rw [max_eq_left (neg_nonneg.mpr h), min_eq_right (by linarith only [h])]; ring

theorem common_support : (Function.support (commonAt z)).Finite := by
  refine (ArithLineBundle.principal _ (num_ne z 0)).finite_support_finDeg.subset ?_
  intro w hw
  rw [Function.mem_support, ArithLineBundle.finDeg_principal,local_num]
  exact (add_pos_of_nonneg_of_pos (le_max_right _ _) ((nonnegative z w).lt_of_ne hw.symm)).ne'

theorem numerator (n : ℕ) : logN (D := D) (num z n) = finitePos D n + content z := by
  rw [logN,← ArithLineBundle.finsum_finDeg_principal _ (num_ne z n),finitePos,
      content,← finsum_add_distrib (finitePos_support D n) (common_support z)]
  congr 1
  funext w
  exact (ArithLineBundle.finDeg_principal _ _ w).trans (local_num z n w)

theorem denominator :
    logN (D := D) (denom z) = dimF D * D.qPilot.logQ + content z + loss D := by
  have h := ledger D 0
  rw [signed_formula z, numerator] at h
  linarith only [h]

theorem joint_exact (n : ℕ) :
    exteriorPositive D n = (archHeight z n - content z) / dimF D := by
  change (finitePos D n + infinitePos D n) / _ = _
  rw [arch_formula z, numerator]
  ring

theorem signed_exact (n : ℕ) :
    finitePart D n = logN (D := D) (num z n) - content z - loss D := by
  rw [finite_balance,numerator, add_sub_cancel_right]

theorem arch_finite (D : InitialThetaData.{0}) (n : ℕ) :
    finitePos D n + infinitePos D n - (loss D + infiniteNeg D n) =
      dimF D * D.qPilot.logQ := by
  have ha := ledger D n
  rw [split_arch] at ha
  linarith only [ha]
end Iut.Pole19
end
