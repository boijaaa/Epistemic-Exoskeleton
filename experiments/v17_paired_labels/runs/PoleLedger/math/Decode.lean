import Probe
noncomputable section
namespace Iut.Probe19
open NumberField Grid18 Pole19
open scoped Classical
variable (D : InitialThetaData.{0})

/-- Each rational ordinate is a positive finite measurement divided by
    the common interpolation value and the norm of the known direction. -/
def normalized (T : Finset ℕ) (r : Index D → ℕ → ℚ) : Prop :=
  ∀ i : Index D, ∀ n ∈ T, Real.exp (readout D (n * direction D i)) =
    whole D T * ((Algebra.norm ℚ (direction D i : D.F) * r i n : ℚ) : ℝ)

def fit (T : Finset ℕ) (r : Index D → ℕ → ℚ) (i : Index D) :=
  Lagrange.interpolate T (fun n : ℕ => (n:ℚ)) (r i)

def decode (T : Finset ℕ) (r : Index D → ℕ → ℚ) : D.F :=
  (∑ i : Index D, (-(fit D T r i).nextCoeff) • (integralBasis D.F).traceDual i) * scale D

theorem available (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    ∃ r : Index D → ℕ → ℚ, normalized D T r := by
  refine ⟨fun i n => Algebra.norm ℚ (n*(direction D i:D.F) - D.E.j) /
      Algebra.norm ℚ (direction D i:D.F), ?_⟩
  intro i n hn
  have hnz := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr (dir_ne D i)
  dsimp only
  rw [mul_div_cancel₀ _ hnz]
  exact canonical D T hT i n hn

theorem fit_charpoly (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : Index D → ℕ → ℚ)
    (hr : normalized D T r) (i : Index D) :
    (Algebra.lmul ℚ D.F (D.E.j / (direction D i : D.F))).charpoly = fit D T r i := by
  have hj : Set.InjOn (fun n : ℕ => (n:ℚ)) ↑T := Nat.cast_injective.injOn
  apply Lagrange.eq_interpolate_of_eval_eq _ hj
  · rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero,
        LinearMap.charpoly_natDegree, hT, dimF]
    exact_mod_cast Nat.lt_succ_self _
  intro n hn
  have hp : 0 < whole D T := by
    rw [exact_raw D T hT, mainValue]
    exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have h := mul_left_cancel₀ hp.ne' ((canonical D T hT i n hn).symm.trans (hr i n hn))
  have he : Algebra.norm ℚ (n*(direction D i:D.F) - D.E.j) =
      Algebra.norm ℚ (direction D i:D.F) * r i n := Rat.cast_injective h
  apply mul_left_cancel₀ ((Algebra.norm_ne_zero_iff (R := ℚ)).mpr (dir_ne D i))
  rw [eval_norm,← he,← map_mul]
  congr 1
  have hu := dir_ne D i
  field_simp

theorem decode_correct (T : Finset ℕ) (hT : T.card = dimF D + 1) (r : Index D → ℕ → ℚ)
    (hr : normalized D T r) : decode D T r = D.E.j := by
  have hc (i : Index D) : -(fit D T r i).nextCoeff =
      (integralBasis D.F).traceDual.repr (D.E.j / scale D) i := by
    rw [← fit_charpoly D T hT r hr,← trace_coeff,Module.Basis.traceDual_repr_apply,Algebra.traceForm_apply]
    congr 1
    rw [← dir_mul D i]
    have hu := dir_ne D i
    have hb := (integralBasis D.F).ne_zero i
    field_simp
  rw [decode]
  simp_rw [hc]
  rw [Module.Basis.sum_repr,div_mul_cancel₀ _ (scale_ne D)]
end Iut.Probe19
end
