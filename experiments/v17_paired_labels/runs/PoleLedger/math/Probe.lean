import Content
import Grid
noncomputable section
namespace Iut.Probe19
open NumberField Arakelov Grid18 Source17 Scope17 Pole19
open scoped Classical
variable (D : InitialThetaData.{0})

theorem swap (w : FinitePlace D.F) (a b : D.F) : w (a-b) = w (b-a) := w.1.map_sub a b

/-- A positive-part measurement at a shift from the ring of integers. -/
def entry (a : 𝓞 D.F) (w : FinitePlace D.F) : ℝ :=
  max (-Real.log (w ((a:D.F) - D.E.j))) 0
def readout (a : 𝓞 D.F) := ∑ᶠ w, entry D a w

theorem pole_fixed (a : 𝓞 D.F) (w : FinitePlace D.F) :
    max (Real.log (w ((a:D.F) - D.E.j))) 0 = max (Real.log (w D.E.j)) 0 := by
  rw [swap D]
  have ha : ‖-FinitePlace.embedding w.maximalIdeal (a:D.F)‖ ≤ 1 := by
    rw [norm_neg]
    exact FinitePlace.norm_le_one D.F w.maximalIdeal a
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq, map_sub, sub_eq_add_neg]
  by_cases hx : ‖FinitePlace.embedding w.maximalIdeal D.E.j‖ ≤ 1
  · have hh := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ha)
    rw [max_eq_right (Real.log_nonpos (norm_nonneg _) hh),
      max_eq_right (Real.log_nonpos (norm_nonneg _) hx)]
  · have hlt := ha.trans_lt (lt_of_not_ge hx)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',max_eq_left hlt.le]

theorem selected_large (a : 𝓞 D.F) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) : 1 < w ((a:D.F) - D.E.j) := by
  have hh := translated_norm D 0 w hw
  rw [FinitePlace.norm_embedding_eq, Nat.cast_zero,sub_zero] at hh
  have hz : 1 < w D.E.j := hh.symm ▸
    (one_lt_inv₀ (D.tateParam w hw).norm_q_pos).mpr (D.tateParam w hw).norm_lt_one
  by_contra! h
  have he := pole_fixed D a w
  rw [max_eq_right (Real.log_nonpos (apply_nonneg w _) h), max_eq_left (Real.log_pos hz).le] at he
  exact (Real.log_pos hz).ne he

theorem only_outside (a : 𝓞 D.F) (w : FinitePlace D.F)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) : entry D a w = 0 :=
  max_eq_right (neg_nonpos.mpr (Real.log_nonneg (selected_large D a w hw).le))

theorem nonzero (a : 𝓞 D.F) : (a:D.F) - D.E.j ≠ 0 := by
  obtain ⟨w,hw⟩ := D.badFinset_nonempty
  have h := selected_large D a w (D.qPilot.mem_bad hw)
  intro he
  rw [he,map_zero] at h
  norm_num at h

theorem at_zero : readout D 0 = finitePos D 0 := by
  rw [readout,finitePos]
  congr 1
  funext w
  rw [positive_read,entry,swap D]
  simp

theorem entry_support (a : 𝓞 D.F) : (Function.support (entry D a)).Finite := by
  refine (ArithLineBundle.principal _ (nonzero D a)).finite_support_finDeg.subset ?_
  intro w hw
  rw [Function.mem_support, ArithLineBundle.finDeg_principal]
  intro h
  exact hw (by rw [entry,h,max_self])

theorem shift_balance (a : 𝓞 D.F) :
    readout D a + Real.log |(Algebra.norm ℚ ((0:𝓞 D.F).val - D.E.j) : ℝ)| =
    readout D 0 + Real.log |(Algebra.norm ℚ ((a:D.F) - D.E.j) : ℝ)| := by
  rw [← ArithLineBundle.finsum_finDeg_principal _ (nonzero D 0),
      ← ArithLineBundle.finsum_finDeg_principal _ (nonzero D a),readout,readout,
      ← finsum_add_distrib (entry_support D a) (ArithLineBundle.principal _ (nonzero D 0)).finite_support_finDeg,
      ← finsum_add_distrib (entry_support D 0) (ArithLineBundle.principal _ (nonzero D a)).finite_support_finDeg]
  congr 1
  funext w
  simp only [ArithLineBundle.finDeg_principal,entry]
  have he := (pole_fixed D a w).trans (pole_fixed D 0 w).symm
  simp only [max_def] at he ⊢
  split_ifs at * <;> linarith

theorem measured (a : 𝓞 D.F) (T : Finset ℕ) (hT : T.card = dimF D + 1) :
    Real.exp (readout D a) = whole D T * (Algebra.norm ℚ ((a:D.F) - D.E.j) : ℝ) := by
  have h := shift_balance D a
  have h0 := ledger D 0
  rw [at_zero] at h
  rw [inf_norm, normValue] at h0
  have hn : (0:ℝ) < (Algebra.norm ℚ ((a:D.F) - D.E.j):ℝ) := by
    apply lt_of_le_of_ne
    · rw [signed_norm D]
      exact Finset.prod_nonneg fun v _ => sq_nonneg _
    · exact Ne.symm (by exact_mod_cast (Algebra.norm_ne_zero_iff (R := ℚ)).mpr (nonzero D a))
  rw [abs_of_pos hn] at h
  rw [show ((0:𝓞 D.F).val) = (0:D.F) by rfl] at h
  rw [Nat.cast_zero] at h0
  have hr : readout D a = loss D + (dimF D:ℝ) * D.qPilot.logQ +
      Real.log (Algebra.norm ℚ ((a:D.F) - D.E.j):ℝ) := by linarith only [h,h0]
  rw [hr, Real.exp_add, Real.exp_add, Real.exp_log hn, exact_raw D T hT, mainValue]

abbrev Index (D : InitialThetaData.{0}) := Module.Free.ChooseBasisIndex ℤ (𝓞 D.F)
def direction (i : Index D) := ∏ j ∈ Finset.univ.erase i, RingOfIntegers.basis D.F j
def scale := ∏ j : Index D, integralBasis D.F j

theorem scale_ne : scale D ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => (integralBasis D.F).ne_zero j

theorem dir_mul (i : Index D) :
    integralBasis D.F i * (direction D i : D.F) = scale D := by
  rw [direction,scale, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  change (algebraMap (𝓞 D.F) D.F) _ = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => (integralBasis_apply D.F j).symm

theorem dir_ne (i : Index D) : (direction D i : D.F) ≠ 0 := by
  intro h
  exact scale_ne D (by rw [← dir_mul D i, h, mul_zero])

theorem trace_coeff (x : D.F) :
    Algebra.trace ℚ D.F x = -(Algebra.lmul ℚ D.F x).charpoly.nextCoeff := by
  change LinearMap.trace ℚ D.F (Algebra.lmul ℚ D.F x) = _
  rw [LinearMap.trace_eq_matrix_trace ℚ (integralBasis D.F),
      Matrix.trace_eq_neg_charpoly_nextCoeff,LinearMap.charpoly_toMatrix]

theorem eval_norm (x : D.F) (n : ℕ) :
    (Algebra.lmul ℚ D.F x).charpoly.eval (n:ℚ) = Algebra.norm ℚ ((n:D.F) - x) := by
  rw [LinearMap.eval_charpoly,Algebra.norm_apply,map_sub (Algebra.lmul ℚ D.F),
    map_natCast (Algebra.lmul ℚ D.F),map_natCast (algebraMap ℚ (Module.End ℚ D.F))]

theorem trace_along (x y u : D.F) (hu : u ≠ 0) (T : Finset ℕ) (hT : T.card = dimF D + 1)
    (h : ∀ n ∈ T, Algebra.norm ℚ (n*u - x) = Algebra.norm ℚ (n*u - y)) :
    Algebra.trace ℚ D.F (x/u) = Algebra.trace ℚ D.F (y/u) := by
  have hd (z : D.F) : (Algebra.lmul ℚ D.F z).charpoly.degree < (T.card : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero,
        LinearMap.charpoly_natDegree,hT,dimF]
    exact_mod_cast Nat.lt_succ_self _
  rw [trace_coeff,trace_coeff]
  suffices he : (Algebra.lmul ℚ D.F (x/u)).charpoly = (Algebra.lmul ℚ D.F (y/u)).charpoly by rw [he]
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (v := fun n : ℕ => (n:ℚ)) T
    Nat.cast_injective.injOn (hd _) (hd _)
  intro n hn
  have hh (z : D.F) : (n:D.F) - z/u = (n*u-z)/u := by field_simp
  rw [eval_norm,eval_norm, hh, hh]
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, h n hn]

theorem fingerprint (T : Finset ℕ) (hT : T.card = dimF D + 1) (x y : D.F)
    (h : ∀ i : Index D, ∀ n ∈ T, Algebra.norm ℚ (n*(direction D i:D.F) - x) =
      Algebra.norm ℚ (n*(direction D i:D.F) - y)) : x = y := by
  have ht : Algebra.traceForm ℚ D.F (x/scale D) = Algebra.traceForm ℚ D.F (y/scale D) := by
    refine (integralBasis D.F).ext fun i => ?_
    have hz (z : D.F) : (z/scale D) * integralBasis D.F i = z / (direction D i:D.F) := by
      rw [← dir_mul D i]
      have hu := dir_ne D i
      have hb := (integralBasis D.F).ne_zero i
      field_simp
    rw [Algebra.traceForm_apply, Algebra.traceForm_apply,hz,hz]
    exact trace_along D x y _ (dir_ne D i) T hT (h i)
  have he : x/scale D - y/scale D = 0 := by
    apply (traceForm_nondegenerate ℚ D.F).1
    intro z
    rw [map_sub,ht,sub_self]
    rfl
  exact (div_left_inj' (scale_ne D)).mp (sub_eq_zero.mp he)

def agrees (T : Finset ℕ) (x : D.F) : Prop :=
  ∀ i : Index D, ∀ n ∈ T, Real.exp (readout D (n * direction D i)) =
    whole D T * (Algebra.norm ℚ (n * (direction D i : D.F) - x) : ℝ)

theorem canonical (T : Finset ℕ) (hT : T.card = dimF D + 1) : agrees D T D.E.j := by
  intro i n _
  have h := measured D (n * direction D i) T hT
  change Real.exp _ = _ * ((Algebra.norm ℚ
    ((algebraMap (𝓞 D.F) D.F) (n * direction D i) - D.E.j)) : ℝ) at h
  rw [map_mul,map_natCast] at h
  exact h

theorem unique (T : Finset ℕ) (hT : T.card = dimF D + 1) (x : D.F) :
    agrees D T x ↔ x = D.E.j := by
  constructor
  · intro h
    have hp : 0 < whole D T := by
      rw [exact_raw D T hT,mainValue]
      exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
    apply fingerprint D T hT
    intro i n hn
    have hz := mul_left_cancel₀ hp.ne' ((h i n hn).symm.trans (canonical D T hT i n hn))
    exact_mod_cast hz
  · rintro rfl
    exact canonical D T hT

theorem exact_local (T : Finset ℕ) (hT : T.card = dimF D + 1) (x : D.F) (hx : agrees D T x)
    (w : FinitePlace D.F) (hw : w ∉ badPlacesOver D.F D.E D.VBad) (n : ℕ) :
    max (-outside D n w) 0 = max (Real.log (w x)) 0 := by
  rw [invariant,pole,if_neg hw,(unique D T hT x).mp hx]

theorem exact_arch (T : Finset ℕ) (hT : T.card = dimF D + 1) (x : D.F) (hx : agrees D T x)
    (v : InfinitePlace D.F) (n : ℕ) :
    max (-(arch D n v)) 0 = v.mult * Real.log (max 1 (v (x - n))) := by
  rw [(unique D T hT x).mp hx,Arch19.local_negative]
end Iut.Probe19
end
