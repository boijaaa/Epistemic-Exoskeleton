/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Concrete.SectionAverage
import Iut.Tower.Basic

namespace Iut
open NumberField WeierstrassCurve Iut.Anabelian WithZero
open scoped Valued Classical
universe u

-- The following argument adapts Iut.Cor312.ThetaData.TwoTorsion to 3.
section
variable {F : Type*} [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {Fbar : Type*} [Field Fbar] [Algebra F Fbar] [IsAlgClosure F Fbar]

open scoped Classical in
/-- **Rational `6`-torsion gives nine rational `3`-torsion points**: `|E(F)[3]| ≥ 9`. -/
theorem nine_le_card_torsionBy_three17 (h6 : SixTorsionRational F E Fbar) :
    3 * 3 ≤ Nat.card ↥(AddSubgroup.torsionBy E.toAffine.Point ((3 : ℕ) : ℤ)) := by
  haveI : IsAlgClosed Fbar := IsAlgClosure.isAlgClosed F
  haveI : CharZero Fbar := charZero_of_injective_algebraMap (algebraMap F Fbar).injective
  have hE : E.baseChange F = E := by
    rw [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]
  haveI : (E.baseChange Fbar).IsElliptic := inferInstanceAs (E.map (algebraMap F Fbar)).IsElliptic
  set f := Affine.Point.baseChange (W' := E) F Fbar with hf
  have hinj : Function.Injective f := Affine.Point.map_injective _
  have hcard : Nat.card ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ))
      = 3 ^ 2 := card_torsionBy_eq_sq' (E.baseChange Fbar) 3 (by decide)
  -- every `3`-torsion point over `F̄` is the image of a `3`-torsion point over `F`
  have hlift : ∀ P : ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ)),
      ∃ Q : ↥(AddSubgroup.torsionBy (E.baseChange F).toAffine.Point ((3 : ℕ) : ℤ)), f Q = P := by
    intro P
    have hP6 : (P : (E.baseChange Fbar).toAffine.Point) ∈
        AddSubgroup.torsionBy (Affine.Point (Affine.baseChange E Fbar)) 6 := by
      have h2 := P.2
      rw [mem_torsionBy_iff'] at h2 ⊢
      have : (6 : ℤ) • (P : (E.baseChange Fbar).toAffine.Point) =
          (2 : ℤ) • (((3 : ℕ) : ℤ) • (P : (E.baseChange Fbar).toAffine.Point)) := by
        rw [smul_smul]; norm_num
      rw [this, h2, smul_zero]
    obtain ⟨Q, hQ⟩ := h6 _ hP6
    refine ⟨⟨Q, ?_⟩, hQ⟩
    rw [mem_torsionBy_iff']
    apply hinj
    rw [map_zsmul, map_zero, hQ]
    exact (mem_torsionBy_iff' _ _).mp P.2
  choose g hg using hlift
  have hginj : Function.Injective g := fun P P' h => Subtype.ext (by rw [← hg P, ← hg P', h])
  haveI : Finite ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  haveI : Finite ↥(AddSubgroup.torsionBy (E.baseChange F).toAffine.Point ((3 : ℕ) : ℤ)) := by
    refine Finite.of_injective (fun Q => (⟨f Q, ?_⟩ :
      ↥(AddSubgroup.torsionBy (E.baseChange Fbar).toAffine.Point ((3 : ℕ) : ℤ)))) ?_
    · rw [mem_torsionBy_iff', ← map_zsmul, (mem_torsionBy_iff' _ _).mp Q.2,
        map_zero]
    · intro Q Q' h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
  have key := Nat.card_le_card_of_injective g hginj
  rw [hcard] at key
  have h' : Nat.card ↥(AddSubgroup.torsionBy (E.baseChange F).toAffine.Point ((3 : ℕ) : ℤ)) =
      Nat.card ↥(AddSubgroup.torsionBy E.toAffine.Point ((3 : ℕ) : ℤ)) := by
    rw [hE]
  rw [← h']
  omega

end
namespace InitialThetaData
variable (D : InitialThetaData.{u})

theorem qOrder_conjugate17 {u v : FinitePlace D.F} {w : FinitePlace D.Fmod}
    (hu : u ∈ badPlacesOver D.F D.E D.VBad) (hv : v ∈ badPlacesOver D.F D.E D.VBad)
    (huw : FinitePlace.LiesOver u w) (hvw : FinitePlace.LiesOver v w) :
    D.qOrder u hu = D.qOrder v hv := by
  haveI : IsGalois D.Fmod D.F := D.prime.galois_deg_prime.1
  have h := D.qOrder_div_ramIdx u hu
  rw [← eq_placeUnder_of_liesOver huw, eq_placeUnder_of_liesOver hvw,
      ← D.qOrder_div_ramIdx v hv, ramIdx_eq_of_liesOver huw hvw] at h
  have hn : (ramIdx D.F v : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' v).ne'
  exact_mod_cast (div_left_inj' hn).mp h

theorem root_dvd_order17 {K : Type u} [Field K] [NumberField K] [Algebra D.F K]
    {v : FinitePlace K} {w : FinitePlace D.F} (h : FinitePlace.LiesOver v w)
    (hw : w ∈ badPlacesOver D.F D.E D.VBad) {n : ℕ} (hn : n ≠ 0) (x : localCompletion v)
    (hx : x ^ n = embedCompletion h ((D.tateParam w hw).q : localCompletion w)) :
    n ∣ relRamIdx v w * D.qOrder w hw := by
  have hy : embedCompletion h ((D.tateParam w hw).q : localCompletion w) ≠ 0 :=
    (map_ne_zero _).mpr (Units.ne_zero _)
  have hv := congrArg (fun z : localCompletion v => Valued.v z) hx
  have hz : Valued.v x ≠ 0 := by
    apply (Valuation.ne_zero_iff _).mpr
    intro h0
    rw [h0, zero_pow hn] at hx
    exact hy hx.symm
  rw [map_pow, ← exp_log hz, valued_embedCompletion, valued_tateParameter_q _
    (isUniformizer_unifAt w), ← exp_nsmul, ← exp_nsmul, exp_inj,
    nsmul_eq_mul, nsmul_eq_mul, ← D.qOrder_eq_orderNat] at hv
  have hd : (n : ℤ) ∣ (relRamIdx v w : ℤ) * D.qOrder w hw := by
    refine ⟨-log (Valued.v x), ?_⟩
    linear_combination hv
  exact_mod_cast hd

theorem ell_dvd_relative17 {v : FinitePlace D.Kt} {w : FinitePlace D.F}
    (h : FinitePlace.LiesOver v w) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    D.ℓ ∣ relRamIdx v w := by
  have hroot := qrootOf_pow D v w h hw
  have hd := D.root_dvd_order17 h hw (n := 2 * D.ℓ)
    (mul_ne_zero two_ne_zero D.prime.ℓ_prime.ne_zero) (qrootOf D v) hroot
  exact (D.coprime_qOrder w hw).dvd_of_dvd_mul_right
    (dvd_trans (dvd_mul_left D.ℓ 2) hd)

set_option maxHeartbeats 1000000 in
theorem six_dvd_qOrder17 (w : FinitePlace D.F) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    6 ∣ D.qOrder w hw := by
  let K : IntermediateField D.F D.Fbar := ⊥
  letI : DecidableEq ↥K := fun x y => Classical.propDecidable (x = y)
  letI : FiniteDimensional D.F ↥K :=
    (IntermediateField.botEquiv D.F D.Fbar).symm.toLinearEquiv.finiteDimensional
  letI : NumberField ↥K := NumberField.of_module_finite D.F ↥K
  obtain ⟨v, hv⟩ := FinitePlace.exists_liesOver (K := ↥K) w
  have he : relRamIdx v w = 1 := by
    have hle := relRamIdx_le_finrank hv
    have hfin : Module.finrank D.F ↥K = 1 := IntermediateField.finrank_bot
    have hne := relRamIdx_ne_zero hv
    omega
  let T := AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ)
  let f : D.E.toAffine.Point →+ (curveK D.E K).toAffine.Point := pointMap D.E (algebraMap D.F ↥K)
  let TK : AddSubgroup (curveK D.E K).toAffine.Point := T.map f
  have ht : TK ≤ AddSubgroup.torsionBy (curveK D.E K).toAffine.Point ((3 : ℕ) : ℤ) := by
    rintro _ ⟨P,hP,rfl⟩
    change P ∈ AddSubgroup.torsionBy D.E.toAffine.Point ((3 : ℕ) : ℤ) at hP
    rw [AddSubgroup.torsionBy.nsmul_iff] at hP ⊢
    rw [← map_nsmul, hP, map_zero]
  have hc : 3 * 3 ≤ Nat.card ↥TK := by
    have hc' : Nat.card ↥T = Nat.card ↥TK :=
      Nat.card_congr (T.equivMapOfInjective f (pointMap_injective D.E (algebraMap D.F ↥K))).toEquiv
    rw [← hc']
    exact nine_le_card_torsionBy_three17 D.E D.global.six_torsion_rational
  have hodd : ∀ z ∈ D.VBad, residueChar z ≠ 2 := by
    intro z hz
    obtain ⟨a,ha⟩ := D.global.bad_odd z hz
    omega
  have hb := isBadPlace_of_liesOver D.E K hv hw
  let S := tateStructureOfTorsion D.E K 3 hodd D.global.bad_multiplicative
    Nat.prime_three (by decide) TK ht hc hb
  have h3 : 3 * 3 ≤ Nat.card ↥(TateStructure.torsion 3 (curveKw D.E K v)) := by
    haveI := S.finite_torsion 3
    let g : (curveK D.E K).toAffine.Point →+ (curveKw D.E K v).toAffine.Point := pointMap (curveK D.E K) (emb K v)
    have hg : ∀ P ∈ TK, g P ∈ TateStructure.torsion 3 (curveKw D.E K v) := by
      intro P hP
      have hP' := ht hP
      rw [AddSubgroup.torsionBy.nsmul_iff] at hP' ⊢
      rw [← map_nsmul, hP', map_zero]
    refine hc.trans (Nat.card_le_card_of_injective (fun P => ⟨g P.1, hg P.1 P.2⟩) ?_)
    intro P Q hpq
    exact Subtype.ext (pointMap_injective (curveK D.E K) (emb K v) (congrArg Subtype.val hpq))
  obtain ⟨x, hx⟩ := S.exists_pow_eq_q 3 (by decide) h3
    (four_le_card_torsion_two D.E K D.twoTorsionRational v S)
  rw [TateStructure.t_q_eq_embedCompletion hv S (D.tateParam w hw) (D.tateParam_tateJ w hw)] at hx
  have hd := D.root_dvd_order17 hv hw (n := 2 * 3) (by decide) x hx
  rw [he, one_mul] at hd
  exact hd

end InitialThetaData
end Iut
