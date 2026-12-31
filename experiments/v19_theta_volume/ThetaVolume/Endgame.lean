import ThetaFinal
import Prime

noncomputable section
namespace Iut.Final22
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB Joint Shift20 Global21
open Filter
open scoped Classical
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048

def auxProduct : ℕ := ThetaCertificate.c * ThetaCertificate.T

theorem product_bounds :
    261*Real.log 13 ≤ Real.log auxProduct ∧ Real.log auxProduct < 275*Real.log 13 := by
  have h : 13^261 ≤ auxProduct ∧ auxProduct < 13^275 := by decide +kernel
  have h1 : (13:ℝ)^261 ≤ auxProduct := by exact_mod_cast h.1
  have h2 : (auxProduct:ℝ) < 13^275 := by exact_mod_cast h.2
  have hp : (0:ℝ) < 13^261 := by positivity
  have hy := Real.log_le_log hp h1
  have hz := Real.log_lt_log (hp.trans_le h1) h2
  rw [Real.log_pow] at hy hz
  norm_num at hy hz
  exact ⟨hy,hz⟩

/-- The arithmetic identification of the support, the Tate orders and the local
    index bounds for the curve is supplied separately in the paper. -/
theorem example17 (D : InitialThetaData.{0}) (he : EvenFive D) (hs : SmallSupport D)
    (hP : mass D = Real.log 13 + Real.log auxProduct)
    (hH : D.qPilot.logQ = 2*(261*Real.log 13 + Real.log auxProduct)) :
    ThetaCertificate.c.Prime ∧ Nat.Prime ThetaCertificate.T ∧
    exterior D < 20*Real.log 13 ∧
    20*Real.log 13 < need D ∧ need D ≤ interior D ∧
    Corollary312Variant (concreteVariantData D) ∧
    Corollary312Variant (concreteVariantDataLit D) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 13)
  obtain ⟨hy,hz⟩ := product_bounds
  refine ⟨ThetaCertificate.c_prime,ThetaCertificate.T_prime,exterior_cap D he hs,?_,
    five_sufficient D he ?_⟩
  · rw [need_five D he,hP,hH]
    linarith only [hp,hz]
  · rw [hP,hH]
    linarith only [hp,hy]

/-- Uniform analytic inputs. The height and radical are free functions.
    In the application their arithmetic meanings and these uniform bounds
    must be verified separately. -/
structure RateInputs (D : ℕ → InitialThetaData.{0}) (height rad X : ℕ → ℝ) : Prop where
  unbounded : Tendsto (fun i => (D i).qPilot.logQ) atTop atTop
  below : ∀ i, (D i).qPilot.logQ ≤ height i
  heightBound : ∀ n : ℕ, ∃ K : ℝ, ∀ i,
    (1-1/((n:ℝ)+2))*height i - K ≤ rad i
  localBound : ∃ B : ℝ, ∀ i,
    rad i ≤ X i + (5/6+1/(6*((D i).ℓ:ℝ)))*height i + B

/-- Rate comparison, without fixing the level. -/
theorem eventually_fraction {D : ℕ → InitialThetaData.{0}} {height rad X : ℕ → ℝ}
    (hr : RateInputs D height rad X) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ i in atTop, (1-η)*need (D i) ≤ meanLabels (D i) * X i + archMean (D i) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (20/η)
  have hl : 1/((n:ℝ)+2) < η/20 := by
    rw [div_lt_iff₀ hη] at hn
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hn,hη]
  have hu : 1/((n:ℝ)+2) ≤ 1/10 := by linarith
  obtain ⟨K,hK⟩ := hr.heightBound n
  obtain ⟨B,hB⟩ := hr.localBound
  filter_upwards [hr.unbounded.eventually
    (eventually_ge_atTop ((B+K)/(η/20-1/((n:ℝ)+2))))] with i hi
  exact relative_rate (D i) (hr.below i) (hK i) (hB i) hu hη.le hη'
    ((div_le_iff₀' (sub_pos.mpr hl)).mp hi)

theorem eventually_total {D : ℕ → InitialThetaData.{0}} {height rad : ℕ → ℝ}
    (hr : RateInputs D height rad (fun i => finiteMass (D i)))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ i in atTop, (1-η)*need (D i) ≤ V (D i) := by
  filter_upwards [eventually_fraction hr hη hη'] with i hi
  rw [exact_vol]
  exact hi

theorem eventually_exact {D : ℕ → InitialThetaData.{0}} {height rad X : ℕ → ℝ}
    (hr : RateInputs D height rad X) (hlevel : ∀ i, (D i).ℓ = (D 0).ℓ) :
    ∀ᶠ i in atTop, need (D i) ≤ meanLabels (D i) * X i + archMean (D i) := by
  obtain ⟨K,hK⟩ := hr.heightBound (4*(D 0).ℓ)
  obtain ⟨B,hB⟩ := hr.localBound
  filter_upwards [hr.unbounded.eventually (eventually_ge_atTop ((B+K)/delta (D 0)))] with i hi
  have hd : delta (D i) = delta (D 0) := by rw [delta_eq,delta_eq,hlevel i]
  have hb : B+K ≤ delta (D i)*height i := by
    rw [hd]
    exact (div_le_iff₀' (delta_pos (D 0))).mp (hi.trans (hr.below i))
  have hk : (1-1/(4*((D i).ℓ:ℝ)+2))*height i-K ≤ rad i := by
    rw [hlevel i]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hK i
  have hc : C (D i)*(D i).qPilot.logQ ≤ X i := by
    linarith only [comparison (D i) (hr.below i) hk (hB i),hb]
  simpa only [zero_div,sub_zero,one_mul] using
    (rate_of_slope (D i) (X := X i) (η := 0) le_rfl (by norm_num)
      (by simpa only [zero_div,sub_zero] using hc))

theorem eventually_both {D : ℕ → InitialThetaData.{0}} {height rad : ℕ → ℝ}
    (hr : RateInputs D height rad (fun i => finiteMass (D i)))
    (hlevel : ∀ i, (D i).ℓ = (D 0).ℓ) :
    ∀ᶠ i in atTop, Corollary312Variant (concreteVariantData (D i)) ∧
      Corollary312Variant (concreteVariantDataLit (D i)) := by
  filter_upwards [eventually_exact hr hlevel] with i hi
  have hv : need (D i) ≤ V (D i) := by rw [exact_vol]; exact hi
  exact ⟨(need_exact _).mpr hv, to_literal ((need_exact _).mpr hv)⟩

#print axioms eventually_both
#print axioms product_bounds
#print axioms example17
#print axioms eventually_fraction
#print axioms eventually_total
#print axioms eventually_exact
end Iut.Final22
end
