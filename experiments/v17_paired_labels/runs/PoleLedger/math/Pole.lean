import NormGrid
noncomputable section
namespace Iut.Pole19
open NumberField Grid18 Source17 Scope17
open scoped Classical
variable (D : InitialThetaData.{0})

def pole (w : FinitePlace D.F) : ℝ :=
  if w ∈ badPlacesOver D.F D.E D.VBad then 0 else max (Real.log (w D.E.j)) 0

theorem integral_shift {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : F) (n : ℕ) :
    max (Real.log (w (x - n))) 0 = max (Real.log (w x)) 0 := by
  have hn : ‖-(n : localCompletion w)‖ ≤ 1 := by
    rw [norm_neg]
    exact IsUltrametricDist.norm_natCast_le_one _ n
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
      map_sub, map_natCast, sub_eq_add_neg]
  by_cases hx : ‖FinitePlace.embedding w.maximalIdeal x‖ ≤ 1
  · have ha := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hn)
    rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha),
      max_eq_right (Real.log_nonpos (norm_nonneg _) hx)]
  · have hlt := hn.trans_lt (lt_of_not_ge hx)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',max_eq_left hlt.le]

theorem invariant (n : ℕ) (w : FinitePlace D.F) :
    max (-outside D n w) 0 = pole D w := by
  unfold outside pole
  split_ifs
  · simp
  · rw [neg_neg, integral_shift]

theorem pole_nonneg (w : FinitePlace D.F) : 0 ≤ pole D w := by
  rw [← invariant D 0 w]
  exact le_max_right _ _

theorem pole_iff (w : FinitePlace D.F) :
    0 < pole D w ↔ w ∉ badPlacesOver D.F D.E D.VBad ∧ 1 < w D.E.j := by
  have hx : D.E.j ≠ 0 := by simpa using translated_ne_zero D 0
  have ha : 0 < w D.E.j := FinitePlace.pos_iff.mpr hx
  unfold pole
  split_ifs with h
  · simp [h]
  · simp [h,Real.log_pos_iff ha.le]

theorem support : (Function.support (pole D)).Finite := by
  refine (outside_finite D 0).subset ?_
  intro w hw he
  exact hw (by rw [← invariant D 0 w, he]; simp)

def loss := ∑ᶠ w, pole D w
def poles := (support D).toFinset
def kept (M : Finset (FinitePlace D.F)) := ∑ w ∈ M, pole D w
def missed (M : Finset (FinitePlace D.F)) := ∑ w ∈ poles D \ M, pole D w

theorem local_balance (n : ℕ) (w : FinitePlace D.F) :
    outside D n w = max (outside D n w) 0 - pole D w := by
  rw [← invariant D n w]
  rcases le_total 0 (outside D n w) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem finite_balance (n : ℕ) :
    finitePart D n = finitePos D n - loss D := by
  rw [finitePos, loss,← finsum_sub_distrib (finitePos_support D n) (support D)]
  exact congrArg finsum (funext (local_balance D n))

theorem ledger (n : ℕ) :
    finitePos D n + infinitePart D n = (dimF D:ℝ) * D.qPilot.logQ + loss D := by
  have h := total D n
  rw [finite_balance] at h
  linarith only [h]

theorem decomposition (M : Finset (FinitePlace D.F)) : missed D M + kept D M = loss D := by
  let U := poles D ∪ M
  have sub : M ⊆ U := Finset.subset_union_right
  have hm : Function.support (pole D) ⊆ ↑U := by
    intro w hw
    exact Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hw)
  have hu : U \ M = poles D \ M := by ext; simp [U]; tauto
  rw [loss, finsum_eq_sum_of_support_subset _ hm, missed, kept, ← hu, Finset.sum_sdiff sub]

theorem partial_upper (M : Finset (FinitePlace D.F)) (n : ℕ) :
    finitePos D n - kept D M + infinitePart D n =
      (dimF D:ℝ) * D.qPilot.logQ + missed D M := by
  linarith only [ledger D n, decomposition D M]

theorem missed_nonneg (M : Finset (FinitePlace D.F)) : 0 ≤ missed D M :=
  Finset.sum_nonneg fun w _ => pole_nonneg D w

theorem kept_le (M : Finset (FinitePlace D.F)) : kept D M ≤ loss D := by
  rw [← decomposition D M]
  exact le_add_of_nonneg_left (missed_nonneg D M)

theorem full_iff (M : Finset (FinitePlace D.F)) :
    kept D M = loss D ↔ poles D ⊆ M := by
  rw [← decomposition D M, eq_comm, add_eq_right]
  constructor
  · intro h w hw
    by_contra hn
    have hl : pole D w ≤ missed D M := Finset.single_le_sum (f := pole D) (fun w _ => pole_nonneg D w)
      (Finset.mem_sdiff.mpr ⟨hw,hn⟩)
    rw [h] at hl
    have he : pole D w ≠ 0 := (Set.Finite.mem_toFinset _).mp hw
    exact he (le_antisymm hl (pole_nonneg D w))
  · intro h
    rw [missed,Finset.sdiff_eq_empty_iff_subset.mpr h,Finset.sum_empty]

theorem kept_mono : Monotone (kept D) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun w _ _ => pole_nonneg D w)

theorem complete_at (n : ℕ) (M : Finset (FinitePlace D.F)) :
    finitePos D n - kept D M = finitePart D n ↔ poles D ⊆ M := by
  rw [finite_balance, sub_right_inj, full_iff]

end Iut.Pole19
end
