import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Numeral

namespace ThetaCertificate

set_option maxHeartbeats 1500000

theorem trial_sound {n : ℕ} (h : trial n = true) (m : ℕ) (hm : 2 ≤ m) (hle : m ≤ n+1) :
    ¬ m ∣ c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [trial,Bool.and_eq_true,bne_iff_ne] at h
    by_cases he : m = n+2
    · subst m
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 (by omega)

theorem c_prime : Nat.Prime c := by
  by_contra hn
  have h := Nat.minFac_sq_le_self (show 0 < c by decide) hn
  have hu : c.minFac ≤ 3173 := by
    by_contra! he
    exact (not_le_of_gt (show c < 3173^2 by decide)) ((Nat.pow_le_pow_left he.le 2).trans h)
  exact trial_sound trialCheck _ (Nat.minFac_prime (show c ≠ 1 by decide)).two_le hu
    (Nat.minFac_dvd c)

variable {K : Type} [Field K]

theorem quad_spec {t : ℕ} (ht : (t:K) = 0) {z : K} (hz : z^2 = 3)
    (n e : ℕ) (he : e < 2^n) :
    (2 + z)^e = ((quad t n e).1:K) + ((quad t n e).2:K)*z := by
  have hm (a : ℕ) : ((a%t:ℕ):K) = (a:K) := by
    have hv := congrArg (fun i : ℕ => (i:K)) (Nat.mod_add_div a t)
    simpa only [Nat.cast_add,Nat.cast_mul,ht,zero_mul,add_zero] using hv
  induction n generalizing e with
  | zero =>
    have he' : e = 0 := by simp at he; exact he
    simp [he',quad]
  | succ n ih =>
    rw [pow_succ] at he
    have hu := ih (e/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr he)
    have hs : (2+z)^((e/2)*2) =
        ((((quad t n (e/2)).1:K)^2 + 3*((quad t n (e/2)).2:K)^2)) +
         (2*(quad t n (e/2)).1*(quad t n (e/2)).2)*z := by
      rw [pow_mul,hu]
      linear_combination ((quad t n (e/2)).2:K)^2 * hz
    rw [quad]
    simp only [beq_iff_eq]
    by_cases h : e%2 = 0
    · rw [if_pos h]
      have hj : e/2*2 = e := by omega
      rw [hj] at hs
      rw [hs]
      simp only [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    · rw [if_neg h]
      have hj : (2+z)^e = (2+z)^((e/2)*2) * (2+z) := by rw [← pow_succ,show e/2*2+1=e by omega]
      rw [hj,hs]
      simp only [hm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      linear_combination (2*(quad t n (e/2)).1*(quad t n (e/2)).2 : K) * hz

theorem small_period {p : ℕ} [hp : Fact (Nat.Prime p)] [CharP K p] {z : K}
    (hz : z^2 = 3) (b₀ : ℕ) : orderOf ((2+z)^b₀) ≤ p+1 := by
  have hh : (frobenius K p z)^2 = z^2 := by
    rw [←map_pow,hz,map_ofNat]
  have hi : (2+z)*(2-z) = 1 := by linear_combination -hz
  have hp2 := hp.out.two_le
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hh with h|h
  · have hr : (2+z)^p = 2+z := by rw [←frobenius_def,map_add,map_ofNat,h]
    have hu : (2+z)^(p-1) = 1 := by
      apply mul_right_cancel₀ (show 2+z ≠ 0 from left_ne_zero_of_mul_eq_one hi)
      rw [←pow_succ,Nat.sub_add_cancel (by omega),hr,one_mul]
    have hb : ((2+z)^b₀)^(p-1) = 1 := by rw [←pow_mul,mul_comm,pow_mul,hu,one_pow]
    exact (Nat.le_of_dvd (by omega : 0 < p-1) (orderOf_dvd_of_pow_eq_one hb)).trans (by omega)
  · have hu : (2+z)^(p+1) = 1 := by
      rw [pow_succ',←frobenius_def,map_add,map_ofNat,h,←sub_eq_add_neg,hi]
    have hb : ((2+z)^b₀)^(p+1) = 1 := by rw [←pow_mul,mul_comm,pow_mul,hu,one_pow]
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hb)

theorem period_limit {x : K} {r p : ℕ} (h : x^(13^(r+1)) = 1) (hs : orderOf x ≤ p+1)
    (hp : p+1 < 13^(r+1)) : x^(13^r) = 1 := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp
    (orderOf_dvd_of_pow_eq_one h)
  have hl : j ≤ r := by
    by_contra! ht
    rw [show j = r+1 by omega] at he
    omega
  exact orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow 13 hl)


theorem force_period {t n r p b₀ : ℕ} [hp : Fact p.Prime] [CharP K p] (hd : p ∣ t)
    (h1 : t+1 = b₀ * 13^(r+1)) (h2 : (t+1)/13 = b₀ * 13^r) (ht : t+1 < 2^n)
    (hpow : quad t n (t+1) = (1,0)) (hp' : p+1 < 13^(r+1))
    {z : K} (hz : z^2 = 3) :
    ((quad t n ((t+1)/13)).1 : K) + ((quad t n ((t+1)/13)).2 : K)*z = 1 := by
  have ht' := (CharP.cast_eq_zero_iff K p t).mpr hd
  have h : ((2+z)^b₀)^(13^(r+1)) = 1 := by
    rw [← pow_mul,← h1,quad_spec ht' hz n _ ht,hpow]
    simp
  rw [← quad_spec ht' hz n _ (lt_of_le_of_lt (Nat.div_le_self _ _) ht),h2,pow_mul]
  exact period_limit h (small_period hz b₀) hp'

theorem lucas {t n r b₀ : ℕ} (ht1 : 1 < t) (ht2 : t%2 = 1) (ht3 : t%3 = 1)
    (h1 : t+1 = b₀ * 13^(r+1)) (h2 : (t+1)/13 = b₀ * 13^r) (ht : t+1 < 2^n)
    (hpow : quad t n (t+1) = (1,0)) (hl : t < (13^(r+1)-1)^2)
    (hg : Nat.gcd (quad t n ((t+1)/13)).2 t = 1) : Nat.Prime t := by
  by_contra hn
  let p := t.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ t := Nat.minFac_dvd t
  haveI : Fact p.Prime := ⟨hp⟩
  have hp' : p+1 < 13^(r+1) := by
    by_contra! hh
    have hu : 13^(r+1)-1 ≤ t.minFac := by change _ ≤ p; omega
    exact hl.not_ge ((Nat.pow_le_pow_left hu 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (3:F) (by decide : 0 < 2)
  have hplus := force_period hd h1 h2 ht hpow hp' hz
  have hminus := force_period hd h1 h2 ht hpow hp' (show (-z)^2 = 3 by rw [neg_sq,hz])
  have h23 (j : ℕ) (hj : t%j = 1) (hj' : Nat.Prime j) : (j:F) ≠ 0 := by
    intro hc
    obtain h|h := (Nat.dvd_prime hj').mp ((CharP.cast_eq_zero_iff F p j).mp hc)
    · exact hp.ne_one h
    · exact (by decide : (0:ℕ) ≠ 1) ((Nat.mod_eq_zero_of_dvd (h ▸ hd : j ∣ t)).symm.trans hj)
  have h2' : (2:F) ≠ 0 := by exact_mod_cast h23 2 ht2 Nat.prime_two
  have h3' : (3:F) ≠ 0 := by exact_mod_cast h23 3 ht3 Nat.prime_three
  have hz' : z ≠ 0 := by intro he; rw [he,zero_pow (by decide)] at hz; exact h3' hz.symm
  have ht' : ((quad t n ((t+1)/13)).2:F) ≠ 0 := by
    intro hc
    have hd' := Nat.dvd_gcd ((CharP.cast_eq_zero_iff F p _).mp hc) hd
    rw [hg] at hd'
    exact hp.not_dvd_one hd'
  apply (mul_ne_zero (mul_ne_zero h2' ht') hz')
  linear_combination hplus - hminus

set_option exponentiation.threshold 2048
theorem T_prime : Nat.Prime T := by
  obtain ⟨_,ht,_,_,_,_,_,ht2,ht3,hl,_,_,_,hpow,hg⟩ := certificate
  exact lucas (r := 260) (b₀ := b) (by decide) ht2 ht3 (by decide) (by decide) ht hpow hl hg

#print axioms c_prime
#print axioms T_prime
end ThetaCertificate
