import Profile
namespace Boundary
open Multiplication BoundaryBridge
variable {b : Nat} {p0 : Fin b} {f : Fin 10 × Fin b → Fin 10 × Fin b}
    {R : List (Fin 10 × Fin b)}

/-- No two distinct blocks can have the same proper set of positions. -/
theorem distinct_cells (hg : Groups f R) (hR : RigidNames p0 f)
    {x y : Fin 10 × Fin b} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y)
    (p : Fin b) (hp : p ∉ cells f x) : cells f x ≠ cells f y := by
  intro he
  let pin := fun ρ => decide (p ∈ cells f ρ)
  have fix : ∀ r ∈ digits 10, r ≠ 0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true := by
    intro r _ _
    exact ⟨f (r,p),hg.mem _,hg.same _,decide_eq_true
      (List.mem_filter.mpr ⟨mem_digits _ _,decide_eq_true (by rw [hg.same])⟩)⟩
  obtain ⟨A,inst,θ,hθ,hn⟩ := witness hg hR (digits_nodup 10) 0 fix
  have hx' : x ∈ restricted R (digits 10) :=
    List.mem_filter.mpr ⟨hx,decide_eq_true (mem_digits _ _)⟩
  have hy' : y ∈ restricted R (digits 10) :=
    List.mem_filter.mpr ⟨hy,decide_eq_true (mem_digits _ _)⟩
  let t := fun ρ => P (if pin ρ then [ρ.1] else digits 10) (block θ (cells f ρ))
  obtain ⟨e,h⟩ := prod_mem_two t _ x y hx' hy' hxy
  have ht : t x = t y := by simp [t,pin,←he,hp]
  have hv : t x * t x = 0 := by
    have hpin : pin x = false := decide_eq_false hp
    let B := fun i => decide (f (x.1,i) = x)
    have hb : block θ (cells f x) = term θ (digits b) B := by
      funext v; exact (term_eq θ (digits b) B v).symm
    unfold t; rw [hpin,if_neg (by decide),hb]
    exact P_sq hθ (vs:=digits 10) (h:=5) (by rw [digits_length]) _ _
  apply hn
  change prod ((restricted R (digits 10)).map t) = _
  rw [h,←ht,hv,zero_mul]

def takes (f : Fin 10 × Fin b → Fin 10 × Fin b) (R : List (Fin 10 × Fin b))
    (r : Fin 10) (B : List (Fin b)) := ∃ x ∈ R, x.1 = r ∧ cells f x = B

theorem single_owner (hg : Groups f R) (hR : RigidNames p0 f)
    {r s : Fin 10} {B : List (Fin b)} (hB : ∃ p, p ∉ B)
    (hr : takes f R r B) (hs : takes f R s B) : r = s := by
  obtain ⟨x,hx,hr,h1⟩ := hr
  obtain ⟨y,hy,hs,h2⟩ := hs
  obtain ⟨p,hp⟩ := hB
  by_cases e : x = y
  · rw [←hr,←hs,e]
  exact (distinct_cells hg hR hx hy e p (by rw [h1];exact hp) (h1.trans h2.symm)).elim

/-- If three distinct rows each contain B or C, then uniqueness fails.
    B and C are represented in the common digit order. -/
theorem two_block_obstruction (hg : Groups f R) (hR : RigidNames p0 f)
    {B C : List (Fin b)} (hB : ∃ p, p ∉ B) (hC : ∃ p, p ∉ C)
    {r s t : Fin 10} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : takes f R r B ∨ takes f R r C)
    (hs : takes f R s B ∨ takes f R s C)
    (ht : takes f R t B ∨ takes f R t C) : False := by
  rcases hr with hr|hr
  · have hs' := hs.resolve_left (fun h => hrs (single_owner hg hR hB hr h))
    have ht' := ht.resolve_left (fun h => hrt (single_owner hg hR hB hr h))
    exact hst (single_owner hg hR hC hs' ht')
  · have hs' := hs.resolve_right (fun h => hrs (single_owner hg hR hC hr h))
    have ht' := ht.resolve_right (fun h => hrt (single_owner hg hR hC hr h))
    exact hst (single_owner hg hR hB hs' ht')
#print axioms distinct_cells
#print axioms two_block_obstruction
end Boundary
