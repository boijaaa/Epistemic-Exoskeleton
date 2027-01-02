import BoundaryArithmetic

/-!
An even-row inequality suffices to rule out equality in the parity bound.
The main statements are conditional on this inequality (EvenCap).
Rigidity, averaging over deleted rows, and the bound on pure rows are proved here.
-/
namespace BoundaryBridge
open Multiplication

def RigidNames {b m : Nat} (p0 : Fin b) (f : Fin m × Fin b → Fin m × Fin b) : Prop :=
  ∀ σ : Fin b → Fin m → Fin m, (∀ r, σ p0 r = r) →
    (∀ p r r', σ p r = σ p r' → r = r') →
    (∀ r q q', f (r,q) = f (r,q') → σ q r = σ q' r) →
    ∀ p r, σ p r = r

def restricted {b m : Nat} (R : List (Fin m × Fin b)) (S : List (Fin m)) :=
  R.filter fun ρ => decide (ρ.1 ∈ S)

def cells {b m : Nat} (f : Fin m × Fin b → Fin m × Fin b) (ρ : Fin m × Fin b) :=
  (digits b).filter fun p => decide (f (ρ.1,p) = ρ)

def Pure {b m : Nat} (f : Fin m × Fin b → Fin m × Fin b)
    (R : List (Fin m × Fin b)) (r : Fin m) : Prop :=
  ∀ ρ ∈ R, ρ.1 = r → (cells f ρ).length ≤ 2

def EvenCap (b m N : Nat) : Prop :=
  ∀ (p0 : Fin b) (f : Fin m × Fin b → Fin m × Fin b) (R : List (Fin m × Fin b)),
    Groups f R → RigidNames p0 f → ∀ S : List (Fin m),
    S.Nodup → S.length = 2*(m/2) → (restricted R S).length ≤ N


/-- Count every group once for each deleted row other than its own. -/
theorem all_rows {b m N : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
    {R : List (Fin m × Fin b)} (hg : Groups f R) (hR : RigidNames p0 f)
    (cap : EvenCap b m N) :
    if m % 2 = 0 then R.length ≤ N else (m-1) * R.length ≤ m*N := by
  have h := cap p0 f R hg hR
  split
  · have h1 := h (digits m) (digits_nodup m) (by rw [digits_length]; omega)
    have eq : restricted R (digits m) = R :=
      List.filter_eq_self.mpr fun ρ _ => decide_eq_true (mem_digits m ρ.1)
    rwa [eq] at h1
  · have each : ∀ r ∈ digits m, (R.filter fun ρ => decide (ρ.1 ≠ r)).length ≤ N := by
      intro r hr
      have len := List.length_erase_of_mem hr
      rw [digits_length] at len
      have eq : restricted R ((digits m).erase r) = R.filter fun ρ => decide (ρ.1 ≠ r) := by
        apply List.filter_congr
        intro ρ _
        apply decide_eq_decide.mpr
        rw [List.Nodup.mem_erase_iff (digits_nodup m)]
        exact ⟨fun u => u.1, fun u => ⟨u,mem_digits m _⟩⟩
      rw [← eq]
      exact h _ ((digits_nodup m).erase _) (by omega)
    have he := total_erase (digits m) (digits_nodup m) Prod.fst R fun ρ _ => mem_digits m _
    have ht := total_le ((digits m).map fun r => (R.filter fun ρ => decide (ρ.1 ≠ r)).length) N
      (by intro n hn; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn; exact each _ hr)
    rw [List.length_map,digits_length] at ht
    rw [digits_length] at he
    have heq : (m-1)*R.length+R.length = m*R.length := by
      rw [← Nat.succ_mul, show (m-1).succ = m by omega]
    omega

/-- Obtain the two numerical inputs using the v0.14 definitions, including
    the initial state and the absence of a displayed final carry. -/
theorem extract {b m N : Nat} (hm : 2 ≤ m) (hmb : m ≤ b)
    (cap : EvenCap b m N) (w : List (Fin b))
    (hw : EnoughByAnswer (times b m (by omega) hmb) ⟨0,by omega⟩ w) :
    ∃ G : Nat, (if m % 2 = 0 then G ≤ N else (m-1) * G ≤ m*N) ∧
        1 + 2*m*b ≤ w.length + G := by
  have good := times_good b m (by omega) hmb
  obtain ⟨p0,w',f,R,rfl,hg,hf,hl⟩ := groups_of_example good
    (digits m) (digits_nodup m) (mem_digits m) (digits b) (digits_nodup b) (mem_digits b)
    (by rw [digits_length]; omega) ⟨0,by omega⟩ hw
  have hR : RigidNames p0 f := by
    intro σ h0 hσ hrow
    exact only_name good hw σ h0 hσ fun t q q' h h' => hrow _ q q' (hf t q q' h h')
  refine ⟨R.length, all_rows hg hR cap, ?_⟩
  rw [digits_length,digits_length] at hl
  rw [Nat.mul_assoc]
  omega

/-- If the improved cap holds on each even subset of the required size,
    no answer-only teaching word can meet the original bound. -/
theorem strict_of_evenCap {b m : Nat} (hb : 41 ≤ b) (hm : m = b-1)
    (cap : EvenCap b m (BoundaryArithmetic.E b (m/2))) (w : List (Fin b))
    (hw : EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ w) :
    Parity.lower b m (Parity.index m) < w.length := by
  obtain ⟨G,hG,hL⟩ := extract (by omega) (by omega) cap w hw
  exact BoundaryArithmetic.strict hb hm hG hL

end BoundaryBridge
