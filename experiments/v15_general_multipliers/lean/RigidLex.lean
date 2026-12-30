import RigidBase
namespace Rigid

abbrev WeightFn := Nat → Nat → Int

def Beats (A D E : WeightFn) (r t : Nat) (g : List Nat) :=
  isum (A r) g < isum (A t) g ∨
  (isum (A r) g = isum (A t) g ∧ (isum (D r) g < isum (D t) g ∨
   (isum (D r) g = isum (D t) g ∧ isum (E r) g < isum (E t) g)))

theorem lexical {F : Shape} {m b : Nat} (A D E : WeightFn)
    (zero : ∀ r, r < m → F b r 0 = [])
    (cert : ∀ r, r < m → ∀ p, p < b → Safe F b r p)
    (cheap : ∀ r, r < m → ∀ p, p < b → F b r p ≠ [] →
       ∀ t, t < m → t ≠ r → (∀ q ∈ F b r p, F b t q ≠ []) →
       Beats A D E r t (F b r p)) : Valid F b m := by
  refine ⟨fun r hr => ⟨zero r hr,fun p hp => (cert r hr p hp).2⟩, ?_⟩
  intro N inside inj anchor same
  have alt (r : Nat) (hr : r < m) (p : Nat) (hp : p < b) (e : F b r p ≠ []) (ne : N p r ≠ r) :
      Beats A D E r (N p r) (F b r p) := by
    apply cheap _ hr _ hp e _ (inside p hp r hr) ne
    intro q hq eq
    have hq' := ((cert r hr p hp).2.2 q hq).1
    have id := anchor _ (inside p hp r hr) _ hq' eq
    apply ne
    exact inj _ hq' _ _ (inside p hp r hr) hr (id.trans (same _ hr _ hp _ hq))
  have e1 := layer A N cert inside inj anchor same (by
    intro r hr p hp h
    by_cases ne : N p r = r
    · rw [ne]; exact Int.le_refl _
    have := alt r hr p hp h ne
    unfold Beats at this; omega)
  have e2 := layer D N cert inside inj anchor same (by
    intro r hr p hp h
    by_cases ne : N p r = r
    · rw [ne]; exact Int.le_refl _
    have := alt r hr p hp h ne
    have := e1 p hp r hr
    unfold Beats at *
    omega)
  have e3 := layer E N cert inside inj anchor same (by
    intro r hr p hp h
    by_cases ne : N p r = r
    · rw [ne]; exact Int.le_refl _
    have ord := alt r hr p hp h ne
    have := e1 p hp r hr
    have := e2 p hp r hr
    unfold Beats at ord
    omega)
  intro p hp r hr
  by_cases h : F b r p = []
  · exact anchor _ hr p hp h
  by_cases ne : N p r = r
  · exact ne
  have ord := alt r hr p hp h ne
  have := e1 p hp r hr
  have := e2 p hp r hr
  have := e3 p hp r hr
  unfold Beats at ord
  omega

/-- The cost of assigning distance u to a pair of signed distance d is
    (u-d)^2-d^2. The minimum is strict at u=d. -/
theorem square (d u : Int) (h : u ≠ d) : d*d - 2*d*d < u*u - 2*u*d := by
  have pos : 0 < (u-d)*(u-d) := by
    by_cases lt : d < u
    · exact Int.mul_pos (by omega) (by omega)
    have h' := Int.mul_pos (show 0 < d-u by omega) (show 0 < d-u by omega)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h' ⊢
    omega
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at pos
  rw [Int.mul_comm d u] at pos
  rw [Int.mul_assoc,Int.mul_assoc 2 u d]
  omega

#print axioms lexical
end Rigid
