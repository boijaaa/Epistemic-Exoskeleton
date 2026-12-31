import Inter
noncomputable section
namespace Iut.Grid18
open NumberField Arakelov Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def finitePos (n : ℕ) := ∑ᶠ w, max (outside D n w) 0
def infinitePos (n : ℕ) := ∑ v, max (arch D n v) 0

theorem finitePos_support (n : ℕ) :
    (Function.support (fun w => max (outside D n w) 0)).Finite := by
  refine (outside_finite D n).subset ?_
  intro w hw h
  exact hw (by dsimp only; rw [h,max_self])

theorem part_le (n : ℕ) : finitePart D n ≤ finitePos D n :=
  finsum_le_finsum' (outside_finite D n) (finitePos_support D n) fun _ => le_max_left _ _

structure Model where
  a : 𝓞 D.F
  b : 𝓞 D.F
  nz : algebraMap (𝓞 D.F) D.F b ≠ 0
  eq : algebraMap (𝓞 D.F) D.F a = D.E.j * algebraMap (𝓞 D.F) D.F b

theorem available : Nonempty (Model D) := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 D.F) D.E.j
  have hn := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := D.F) hb
  exact ⟨⟨a,b,hn,(div_eq_iff hn).mp h⟩⟩

variable {D} (z : Model D)
def denom := algebraMap (𝓞 D.F) D.F z.b
def num (n : ℕ) := algebraMap (𝓞 D.F) D.F (z.a - n * z.b)
def logN (x : D.F) := Real.log |(Algebra.norm ℚ x : ℝ)|

theorem num_formula (n : ℕ) : num z n = (D.E.j - n) * denom z := by
  rw [num, map_sub, z.eq,map_mul, map_natCast, denom, sub_mul]

theorem num_ne (n : ℕ) : num z n ≠ 0 := by
  rw [num_formula]
  exact mul_ne_zero (translated_ne_zero D n) z.nz

theorem finite_cap (n : ℕ) : finitePos D n ≤ logN (D := D) (num z n) := by
  rw [logN,← ArithLineBundle.finsum_finDeg_principal _ (num_ne z n)]
  apply finsum_le_finsum' (finitePos_support D n) (ArithLineBundle.finite_support_finDeg _)
  intro w
  rw [ArithLineBundle.finDeg_principal]
  have lo : 0 ≤ -Real.log (w (num z n)) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (FinitePlace.pos_iff.mpr (num_ne z n)).le
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _
  refine max_le ?_ lo
  rw [outside]
  split_ifs
  · exact lo
  have h : w (denom z) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal _
  have hx : 0 < w (D.E.j - n) := FinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < w (denom z) := FinitePlace.pos_iff.mpr z.nz
  rw [num_formula, map_mul,Real.log_mul hx.ne' hy.ne']
  have hb := Real.log_nonpos hy.le h
  linarith only [hb]


def archHeight (n : ℕ) : ℝ :=
  ∑ v : InfinitePlace D.F, max (v.mult * Real.log (v (num z n))) (v.mult * Real.log (v (denom z)))

theorem arch_formula (n : ℕ) :
    infinitePos D n = archHeight z n - logN (D := D) (num z n) := by
  rw [infinitePos,archHeight,logN]
  have h := ArithLineBundle.sum_infDeg_principal _ (num_ne z n)
  rw [sub_eq_add_neg,← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  change max (-(v.mult * Real.log (v (D.E.j - n)))) 0 =
    max _ _ + -(v.mult * Real.log (v (num z n)))
  have hx : 0 < v (D.E.j - n) := InfinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < v (denom z) := InfinitePlace.pos_iff.mpr z.nz
  rw [num_formula,map_mul,Real.log_mul hx.ne' hy.ne',mul_add, ← max_add_add_right,
    add_neg_cancel, max_comm 0]
  congr 1
  ring

theorem joint_cap (n : ℕ) :
    exteriorPositive D n ≤ archHeight z n / dimF D := by
  have hu := finite_cap z n
  have hv := arch_formula z n
  change (finitePos D n + infinitePos D n) / (dimF D:ℝ) ≤ _
  exact div_le_div_of_nonneg_right (by linarith only [hu,hv]) (dim_pos D).le

theorem signed_cap (n : ℕ) :
    finitePart D n + infinitePart D n ≤ logN (D := D) (denom z) := by
  have hs : infinitePart D n = -logN (D := D) (D.E.j - n) :=
    ArithLineBundle.sum_infDeg_principal _ (translated_ne_zero D n)
  have ht := (part_le D n).trans (finite_cap z n)
  have hj : (Algebra.norm ℚ (D.E.j - n) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr (translated_ne_zero D n)
  have hb : (Algebra.norm ℚ (denom z) : ℝ) ≠ 0 := by
    exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ) (x := denom z)).mpr z.nz
  rw [num_formula, logN, map_mul, Rat.cast_mul, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hj) (abs_ne_zero.mpr hb)] at ht
  rw [hs,logN,logN]
  linarith only [ht]

end Iut.Grid18
end
