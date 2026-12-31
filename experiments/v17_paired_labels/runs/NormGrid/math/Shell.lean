import CurveShift
import Scout

noncomputable section
namespace Iut.Scout18
open NumberField Wall WallEquiv LocalTheory Origin BlindA BlindB

set_option maxHeartbeats 1400000

/-- A divisor of the absolute index supplies a point of the shell even at wild primes. -/
theorem radius_of_dvd {K : Type} [Field K] [NumberField K]
    {v : FinitePlace K} {p : Nat.Primes} (hv : residueChar v = p)
    {q : ℕ} (hq : 0 < q) (hqp : q + 2 ≤ (p : ℕ)) (hd : q ∣ ramIdx K v) :
    1 - 1 / (q : ℝ) ≤ LocalConstruct.logShellRadius v p := by
  obtain ⟨b, hb⟩ := hd
  have he : (0 : ℝ) < ramIdx K v := by exact_mod_cast ramIdx_pos' v
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk : (b : ℝ) / ramIdx K v = 1 / (q : ℝ) := by
    rw [div_eq_div_iff he.ne' hq'.ne', hb, Nat.cast_mul, one_mul, mul_comm]
  have hlt : (q : ℝ) < (p : ℝ) - 1 := by
    have : (q : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hqp
    linarith
  rw [← hk]
  refine radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) b ?_
  rw [hk]
  exact one_div_lt_one_div_of_lt hq' hlt

variable (D : InitialThetaData.{0})

/-- Integral places where the order at either elliptic value has a nonzero residue. -/
theorem forced_radius {p : Nat.Primes} (hp : 5 ≤ (p : ℕ))
    (v : FinitePlace D.Fmod) (hv : residueChar v = p)
    (hj : v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1) :
    (¬ (3 : ℤ) ∣ ordAt v D.jmod →
      (2 : ℝ)/3 ≤ LocalConstruct.logShellRadius (D.V.sectFin v) p) ∧
    (¬ (2 : ℤ) ∣ ordAt v (D.jmod - 1728) →
      (1 : ℝ)/2 ≤ LocalConstruct.logShellRadius (D.V.sectFin v) p) := by
  let z := D.V.sectFin v
  let w : FinitePlace D.F := placeUnder (k := D.F) z
  have hzv : FinitePlace.LiesOver z v := D.V.sectFin_liesOver v
  have hzw : FinitePlace.LiesOver z w := liesOver_placeUnder z
  have hwv : FinitePlace.LiesOver w v := by
    haveI : z.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hzv
    haveI : z.maximalIdeal.asIdeal.LiesOver w.maximalIdeal.asIdeal := hzw
    exact Ideal.LiesOver.tower_bot z.maximalIdeal.asIdeal _ _
  have hz : residueChar z = p := (residueChar_eq_of_liesOver hzv).trans hv
  have hd : relRamIdx w v ∣ ramIdx D.Kt z := by
    rw [ramIdx_eq_mul hzw, ramIdx_eq_mul hwv]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h := forced_ramification D.E hwv (D.global.stable_reduction w) D.jmod rfl hj
  constructor
  · intro h3
    have hdiv : 3 ∣ ramIdx D.Kt z := dvd_trans (h.1 h3) hd
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 3) hp hdiv)
    norm_num
  · intro h2
    have hdiv : 2 ∣ ramIdx D.Kt z := dvd_trans (h.2 h2) hd
    refine le_trans ?_ (radius_of_dvd hz (by decide : 0 < 2) (by omega) hdiv)
    norm_num

/-- Every selected bad place above p ≥ 5 gains at least 1/5 over the uniform 2/5. -/
theorem radius_bad_large {p : Nat.Primes} (hp : 5 ≤ (p : ℕ)) (v : FinitePlace D.Kt)
    (hv : residueChar v = p) (hb : IsBadK D v) :
    (3 : ℝ)/5 ≤ LocalConstruct.logShellRadius v p := by
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  obtain ⟨b, he⟩ := bad_ramification D v hb
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by
    have hpos := ramIdx_pos' v
    rw [he,h,mul_zero] at hpos
    omega)
  let k := (D.ℓ/4+1)*b
  have hr : (0 : ℝ) < ramIdx D.Kt v := by exact_mod_cast ramIdx_pos' v
  have lo : (1 : ℝ)/4 < (k : ℝ) / ramIdx D.Kt v := by
    rw [div_lt_div_iff₀ (by norm_num) hr, one_mul]
    have hn : ramIdx D.Kt v < k*4 := by
      rw [he, show k*4 = ((D.ℓ/4+1)*4)*b by unfold k; ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hb0
    exact_mod_cast hn
  have hi : (k : ℝ) / ramIdx D.Kt v ≤ 2/5 := by
    rw [div_le_div_iff₀ hr (by norm_num)]
    have hn : k*5 ≤ 2*ramIdx D.Kt v := by
      rw [he, show k*5 = ((D.ℓ/4+1)*5)*b by unfold k; ring, ← mul_assoc]
      exact Nat.mul_le_mul_right b (by omega)
    exact_mod_cast hn
  have hpr : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hcut : 1 / ((p : ℝ) - 1) < (k : ℝ) / ramIdx D.Kt v :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) (by linarith)) lo
  exact le_trans (by linarith only [hi] : (3 : ℝ)/5 ≤ 1 - (k : ℝ) / ramIdx D.Kt v)
    (radius_ge_cut hv (p.2.odd_of_ne_two (by omega)) k hcut)

end Iut.Scout18
end
