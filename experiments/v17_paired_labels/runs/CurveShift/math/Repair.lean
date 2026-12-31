import Target

namespace Iut.Scope17
/-- This criterion uses only the step and the original order. It also
applies outside InitialThetaData, for example to synthetic records. -/
theorem repair (a L e : ℕ) (hL : ¬ 3 ∣ L) :
    (∃ k : ℕ, 6 ∣ a + 2*L*e*k) ↔ 2 ∣ a ∧ (3 ∣ e → 3 ∣ a) := by
  constructor
  · rintro ⟨k,h⟩
    constructor
    · have hb : 2 ∣ 2*L*e*k := by rw [mul_assoc 2,mul_assoc 2]; exact dvd_mul_right _ _
      exact (Nat.dvd_add_left hb).mp (dvd_trans (by decide : 2 ∣ 6) h)
    · intro he
      have hb : 3 ∣ 2*L*e*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _
      exact (Nat.dvd_add_left hb).mp (dvd_trans (by decide : 3 ∣ 6) h)
  · rintro ⟨ha,he⟩
    generalize hn : 2*L*e = n
    have h2 : 2 ∣ n := by rw [← hn,mul_assoc]; exact dvd_mul_right _ _
    have h3 : 3 ∣ n → 3 ∣ a := by
      intro h
      rw [← hn] at h
      exact he ((Nat.prime_three.dvd_mul.mp h).resolve_left
        (fun h' => hL ((Nat.prime_three.dvd_mul.mp h').resolve_left (by decide))))
    by_cases h : 6 ∣ a
    · exact ⟨0,by simpa using h⟩
    by_cases h1 : 6 ∣ a+n
    · exact ⟨1,by simpa using h1⟩
    have hv : 3 ∣ a ∨ 3 ∣ a + 1 ∨ 3 ∣ a + 2 := by
      have := Nat.mod_add_div a 3
      have := Nat.mod_lt a (by decide : 0 < 3)
      rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h|h|h <;> omega
    have hw : 3 ∣ n ∨ 3 ∣ n + 1 ∨ 3 ∣ n + 2 := by
      have := Nat.mod_add_div n 3
      have := Nat.mod_lt n (by decide : 0 < 3)
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h|h|h <;> omega
    exact ⟨2,by rcases hv with h|h|h <;> rcases hw with r|r|r <;> omega⟩

theorem parity_barrier (a L e : ℕ) (ha : ¬ 2 ∣ a) (k : ℕ) :
    ¬ 6 ∣ a + 2*L*e*k := by
  intro h
  have hb : 2 ∣ 2*L*e*k := by rw [mul_assoc 2,mul_assoc 2]; exact dvd_mul_right _ _
  exact ha ((Nat.dvd_add_left hb).mp (dvd_trans (by decide : 2 ∣ 6) h))
end Iut.Scope17
#print axioms Iut.Scope17.repair
#print axioms Iut.Scope17.parity_barrier
