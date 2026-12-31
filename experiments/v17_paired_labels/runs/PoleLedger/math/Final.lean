import Content
import Support
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

theorem denominator_iff (z : Model D) :
    Corollary312Variant (concreteVariantData D) ↔
      logN (D := D) (denom z) - content z - loss D ≤ dimF D * ceiling312 D := by
  rw [target D 0, rest, conservation, denominator,add_sub_right_comm,add_sub_cancel_right,
     add_sub_cancel_right, mul_le_mul_iff_right₀ (dim_pos D)]

theorem product_iff (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N) :
    Corollary312Variant (concreteVariantData D) ↔
      (extract N (base D):ℝ) ≤ Real.exp ((dimF D:ℝ) * ceiling312 D) * shared D := by
  have hp : (0:ℝ) < shared D := by exact_mod_cast overlap_pos D
  rw [recovery D T hT N hn,Nat.cast_mul, mul_le_mul_iff_left₀ hp,← selected_cast,mainValue,
    Real.exp_le_exp, mul_le_mul_iff_right₀ (dim_pos D),target D 0,rest,conservation]

theorem via_shared_min (T : Finset ℕ) (hT : T.card = dimF D + 1) (N : ℕ) (hn : whole D T = N)
    (h : (extract N (base D) : ℝ) ≤ Real.exp ((dimF D:ℝ) * Bridge19.limit D) * sharedMin D) :
    Corollary312Variant (concreteVariantData D) := by
  apply (product_iff D T hT N hn).mpr
  refine h.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Bridge19.limit_le D) (dim_pos D).le)) ?_ (Nat.cast_nonneg _) (Real.exp_pos _).le)
  exact_mod_cast Nat.le_of_dvd (overlap_pos D) (min_shared_dvd D)

theorem via_mask (z : Model D) (M : Finset (FinitePlace D.F))
    (h : logN (D := D) (denom z) - content z - kept D M ≤ dimF D * Bridge19.limit D) :
    Corollary312Variant (concreteVariantData D) := by
  apply Bridge19.close D
  linarith only [h,denominator z,kept_le D M]

theorem via_samples (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : ℕ → ℝ)
    (hr : ∀ i ∈ T, divisor T i < 0 → r i ≤ value D i) (M : Finset (FinitePlace D.F))
    (h : upper D T r M ≤ Real.exp ((dimF D:ℝ) * Bridge19.limit D)) :
    Corollary312Variant (concreteVariantData D) :=
  Bridge19.close D (Real.exp_le_exp.mp ((comparison D T hT r hr M).trans h))

theorem via_counts (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (S : Finset (FinitePlace D.F)) (hs : S ⊆ poles D)
    (h : whole D T ≤ (supportProduct D S:ℝ) * Real.exp ((dimF D:ℝ) * Bridge19.limit D)) :
    Corollary312Variant (concreteVariantData D) := by
  have hp : (0:ℝ) < extProduct D := by rw [← ext_cast]; exact Real.exp_pos _
  have hc : 0 < extProduct D := by exact_mod_cast hp
  have hi : (supportProduct D S:ℝ) ≤ extProduct D := by
    exact_mod_cast Nat.le_of_dvd hc (support_dvd D S hs)
  rw [exact_raw D T hT,ext_cast] at h
  exact Bridge19.close D (Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hp).mp
    (h.trans (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le))))
end Iut.Pole19
end
