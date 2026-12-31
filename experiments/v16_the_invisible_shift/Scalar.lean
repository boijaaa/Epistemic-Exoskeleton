import Joint
namespace Iut.Joint
/-- A diagnostic family of scalar inputs. This does not assert that they
are realized by curves. At level five, labels one and two, a shift by
ten in the order raises the normalized q-degree by one. -/
theorem invisible_shift (B : ℝ) :
    ∃ t A : ℕ, A = 10*t+6 ∧ Nat.Coprime 5 A ∧ 2*5 ∣ 5*A ∧
      (A:ℝ)/10 - t = 3/5 ∧ 4*(A:ℝ)/10 - (4*(t:ℝ)+2) = 2/5 ∧
      Period (2*((A:ℝ)/10 - t)) 5 ∧ Period (2*(4*(A:ℝ)/10 - (4*(t:ℝ)+2))) 5 ∧
      B + (A:ℝ)/10 < ((t:ℝ)+(4*(t:ℝ)+2))/2 := by
  obtain ⟨t,ht⟩ := exists_nat_gt B
  refine ⟨t,10*t+6,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Nat.Coprime
    rw [Nat.gcd_rec, show (10*t+6) % 5 = 1 by omega]
    decide
  · exact ⟨5*t+3,by omega⟩
  · push_cast; ring
  · push_cast; ring
  · convert rational_period (L := 5) (a := 6) (by decide) (by decide) 0 using 1
    push_cast; ring
  · convert rational_period (L := 5) (a := 4) (by decide) (by decide) 0 using 1
    push_cast; ring
  · push_cast
    linarith only [ht,Nat.cast_nonneg t (α := ℝ)]
end Iut.Joint
#print axioms Iut.Joint.invisible_shift
