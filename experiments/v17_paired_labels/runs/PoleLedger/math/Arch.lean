import NormGrid

noncomputable section
namespace Iut.Arch19
open NumberField Arakelov Source17 Grid18
open scoped Classical

variable (D : InitialThetaData.{0})

/-- Magnitude of precisely the negative infinite-place terms, before division by d. -/
def infiniteNeg (n : ℕ) : ℝ := ∑ v, max (-(arch D n v)) 0

theorem infiniteNeg_nonneg (n : ℕ) : 0 ≤ infiniteNeg D n :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem split_arch (n : ℕ) :
    infinitePart D n = infinitePos D n - infiniteNeg D n := by
  rw [infinitePart, infinitePos, infiniteNeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases le_total 0 (arch D n v) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

theorem negative_norm (n : ℕ) :
    infiniteNeg D n = infinitePos D n + Real.log (normValue D n) := by
  have h := split_arch D n
  rw [inf_norm, abs_of_pos (positive D n)] at h
  linarith only [h]

section
variable {D} (z : Model D)

/-- Exact counterpart of Grid18.arch_formula for the opposite sign. -/
theorem negative_formula (n : ℕ) :
    infiniteNeg D n = archHeight z n - logN (D := D) (denom z) := by
  rw [infiniteNeg, archHeight, logN]
  have h := ArithLineBundle.sum_infDeg_principal (denom z) z.nz
  rw [sub_eq_add_neg, ← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  change max (-(-(v.mult * Real.log (v (D.E.j - n))))) 0 =
    max _ _ + -(v.mult * Real.log (v (denom z)))
  have hx : 0 < v (D.E.j - n) := InfinitePlace.pos_iff.mpr (translated_ne_zero D n)
  have hy : 0 < v (denom z) := InfinitePlace.pos_iff.mpr z.nz
  rw [neg_neg, num_formula, map_mul, Real.log_mul hx.ne' hy.ne', mul_add,
    ← max_add_add_right, add_neg_cancel, add_neg_cancel_right]

theorem signed_formula (n : ℕ) :
    infinitePart D n = logN (D := D) (denom z) - logN (D := D) (num z n) := by
  rw [split_arch, arch_formula z, negative_formula z]
  ring

end

theorem local_negative (n : ℕ) (v : InfinitePlace D.F) :
    max (-(arch D n v)) 0 = v.mult * Real.log (max 1 (v (D.E.j - n))) := by
  rw [arch, neg_neg]
  rcases le_total 1 (v (D.E.j - n)) with h | h
  · rw [max_eq_right h, max_eq_left (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h))]
  · have hx : 0 < v (D.E.j - n) := InfinitePlace.pos_iff.mpr (translated_ne_zero D n)
    rw [max_eq_left h, Real.log_one, mul_zero,
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos hx.le h))]

/-- The two distances from J to m and m+k have sum at least k. -/
theorem separation (m k : ℕ) (v : InfinitePlace D.F) :
    (k : ℝ) ≤ v (D.E.j - m) + v (D.E.j - ↑(m+k)) := by
  let x := D.E.j - m
  let y := D.E.j - ↑(m+k)
  have h : v (x + -y) ≤ v x + v (-y) := v.1.add_le _ _
  have hy : v (-y) = v y := v.1.map_neg _
  rw [hy, show x + -y = (k : D.F) by unfold x y; rw [Nat.cast_add]; ring,
    InfinitePlace.map_natCast] at h
  exact h

/-- At every embedding the product of the distances truncated below at 1
is at least k-1. This estimate needs neither the model nor the finite places. -/
theorem pair_lower (m k : ℕ) (hk : 1 < k) :
    (dimF D : ℝ) * Real.log ((k : ℝ) - 1) ≤ infiniteNeg D m + infiniteNeg D (m+k) := by
  have hd : (dimF D : ℝ) = ∑ v : InfinitePlace D.F, (v.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  rw [hd, Finset.sum_mul, infiniteNeg, infiniteNeg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [local_negative, local_negative, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let a := max 1 (v (D.E.j - m))
  let b := max 1 (v (D.E.j - ↑(m+k)))
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have hs : (k : ℝ) ≤ a + b :=
    (separation D m k v).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hp : (k : ℝ) - 1 ≤ a*b := by
    linarith only [hs, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  change _ ≤ Real.log a + Real.log b
  rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' (zero_lt_one.trans_le hb).ne']
  exact Real.log_le_log (sub_pos.mpr (by exact_mod_cast hk)) hp

theorem one_of_pair (m k : ℕ) (hk : 1 < k) :
    (dimF D : ℝ) * Real.log ((k : ℝ) - 1) / 2 ≤
      max (infiniteNeg D m) (infiniteNeg D (m+k)) := by
  linarith only [pair_lower D m k hk,
    le_max_left (infiniteNeg D m) (infiniteNeg D (m+k)),
    le_max_right (infiniteNeg D m) (infiniteNeg D (m+k))]

/-- Translating by k increases the negative mass by at most d log(1+k). -/
theorem shift_upper (m k : ℕ) :
    infiniteNeg D (m+k) ≤ infiniteNeg D m + (dimF D : ℝ) * Real.log (1 + (k : ℝ)) := by
  have hd : (dimF D : ℝ) = ∑ v : InfinitePlace D.F, (v.mult : ℝ) := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  rw [hd, Finset.sum_mul, infiniteNeg, infiniteNeg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [local_negative, local_negative, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let a := max 1 (v (D.E.j - m))
  have ha : 1 ≤ a := le_max_left _ _
  have h : v ((D.E.j - m) + -(k : D.F)) ≤ v (D.E.j - m) + v (-(k : D.F)) :=
    v.1.add_le _ _
  have he : v (-(k : D.F)) = v (k : D.F) := v.1.map_neg _
  rw [he, InfinitePlace.map_natCast,
    show (D.E.j - m) + -(k : D.F) = D.E.j - ↑(m+k) by rw [Nat.cast_add]; ring] at h
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hu : a + (k : ℝ) ≤ a * (1 + (k : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_right ha hk]
  change _ ≤ Real.log a + Real.log (1 + (k : ℝ))
  rw [← Real.log_mul (zero_lt_one.trans_le ha).ne' (show 1 + (k : ℝ) ≠ 0 by positivity)]
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  exact (max_le (ha.trans (le_add_of_nonneg_right hk))
    (h.trans (add_le_add (le_max_right _ _) le_rfl))).trans hu

/-- A direct criterion for the archimedean part to consist entirely of
nonpositive terms, with a quantitative bound on their total magnitude. -/
theorem large_shift (n : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (hn : ∀ v : InfinitePlace D.F, v D.E.j + r ≤ (n : ℝ)) :
    infinitePos D n = 0 ∧ (dimF D : ℝ) * Real.log r ≤ infiniteNeg D n := by
  have h (v : InfinitePlace D.F) : r ≤ v (D.E.j - n) := by
    have ht := separation D 0 n v
    rw [Nat.cast_zero, sub_zero, zero_add] at ht
    linarith only [ht, hn v]
  constructor
  · rw [infinitePos]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [arch]
    exact max_eq_right
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (hr.trans (h v)))))
  · have hd : (dimF D : ℝ) = ∑ v : InfinitePlace D.F, (v.mult : ℝ) := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    rw [hd, Finset.sum_mul, infiniteNeg]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [local_negative]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le hr) ((h v).trans (le_max_right _ _)))
      (Nat.cast_nonneg _)

/-- For fixed D the negative mass becomes arbitrarily large as n grows. -/
theorem eventually_large (B : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, infinitePos D n = 0 ∧ B ≤ infiniteNeg D n := by
  let r := max 1 (Real.exp (B / (dimF D : ℝ)))
  let M := ∑ v : InfinitePlace D.F, v D.E.j
  obtain ⟨N,hN⟩ := exists_nat_gt (M + r)
  refine ⟨N, fun n hn => ?_⟩
  have hr : 1 ≤ r := le_max_left _ _
  have hs (v : InfinitePlace D.F) : v D.E.j + r ≤ (n : ℝ) := by
    have hv : v D.E.j ≤ M :=
      Finset.single_le_sum (f := fun w : InfinitePlace D.F => w D.E.j)
        (fun w _ => apply_nonneg w _) (Finset.mem_univ v)
    exact (add_le_add hv le_rfl).trans (hN.le.trans (Nat.cast_le.mpr hn))
  obtain ⟨hz,hl⟩ := large_shift D n r hr hs
  refine ⟨hz, le_trans ?_ hl⟩
  rw [mul_comm, ← div_le_iff₀ (dim_pos D)]
  exact (Real.le_log_iff_exp_le (zero_lt_one.trans_le hr)).mpr (le_max_right _ _)

end Iut.Arch19
end
