import Naming
namespace Boundary
open Multiplication BoundaryBridge
variable {α Q V A : Type} [Ring2 A] {k : Nat}

def block (θ : Q → V → A) (d : List Q) (v : V) := prod (d.map fun p => θ p v)

def valAt (θ : Q → V → A) (c : α → List V) (d : α → List Q) (x : α) :=
  P (c x) (block θ (d x))

def mass (L : List α) (d : α → List Q) := (L.bind d).length

theorem short_bound {θ : Q → V → A} {vs : List V} (hs : ∀ p v, θ p v * θ p v = 0)
    (hv : vs.length = 2*k) (D : List Q) (hk : k ≤ D.length) (hd : ∀ p, p ∈ D)
    (d : α → List Q) (L : List α) (hL : ∀ x ∈ L, (d x).length ≤ 2)
    (hn : prod (L.map fun x => P vs (block θ (d x))) ≠ 0) :
    L.length ≤ limit D.length k := by
  apply Classical.byContradiction; intro hc; apply hn
  have sub : ∀ g ∈ L.map (fun x => block θ (d x)), Short θ D g := by
    intro g hg; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    have h := hL x hx
    have hx' : ∀ p, θ p ∈ atoms θ D :=
      fun p => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hd p,rfl⟩)
    match d x, h with
    | [],_ => exact shortOne θ _ (List.mem_cons_self _ _)
    | [p],_ =>
      apply shortOne θ
      have e : block θ [p] = θ p := by funext v; simp [block,prod,mul_one]
      rw [e]; exact hx' p
    | [p,q],_ =>
      exact .inr ⟨_,hx' p,_,hx' q,by funext v; simp [block,prod,mul_one]⟩
    | _::_::_::_,h => simp at h
  have e := cap θ hs hv D hk _ sub (by rw [List.length_map];omega)
  rw [List.map_map] at e; exact e

theorem single_bound {θ : Q → V → A} {vs : List V} (hs : ∀ p v, θ p v * θ p v = 0)
    (hv : vs.length = 2*k) (D : List Q) (hd : ∀ p, p ∈ D)
    (d : α → List Q) (L : List α) (hL : ∀ x ∈ L, (d x).length ≤ 1)
    (hn : prod (L.map fun x => P vs (block θ (d x))) ≠ 0) :
    L.length ≤ D.length := by
  letI : DecidableEq (V → A) := Classical.typeDecidableEq _
  let gs := L.map fun x => block θ (d x)
  have sub : ∀ g ∈ gs, g ∈ D.map θ := by
    intro g hg; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    have h := hL x hx
    cases e : d x with
    | nil =>
      exfalso; apply hn; apply prod_eq_zero _ _ _ hx
      rw [e]; exact sum_ones _ vs hv
    | cons p l =>
      cases l with
      | nil => exact List.mem_map.mpr ⟨p,hd p,by funext v; simp [block,prod,mul_one]⟩
      | cons q l => simp [e] at h
  have hs' : ∀ a ∈ gs, P vs a * P vs a = 0 := by
    intro a ha
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (sub a ha)
    unfold P
    rw [sum_mul_self]; exact sum_eq_zero _ _ (fun v _ => hs p v)
  have hz : prod (gs.map (P vs)) ≠ 0 := by unfold gs; rw [List.map_map]; exact hn
  have := length_le_of_subset _ _ (distinct _ _ hs' hz) sub
  simpa [gs] using this

theorem units (L : List α) (d : α → List Q) (pin : α → Bool) (bad : α → Bool)
    (hp : ∀ x ∈ L, pin x = true → 2 ≤ (d x).length ∧ ((d x).length = 2 → bad x = true))
    (he : ∀ x ∈ L, pin x = false → 1 ≤ (d x).length) :
    3*L.length ≤ mass L d + (L.filter fun x => !pin x && decide ((d x).length ≤ 2)).length +
    (L.filter fun x => !pin x && decide ((d x).length ≤ 1)).length + (L.filter bad).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h := ih (fun y hy => hp _ (List.mem_cons_of_mem _ hy))
      (fun y hy => he _ (List.mem_cons_of_mem _ hy))
    have hp' := hp x (List.mem_cons_self _ _)
    have he' := he x (List.mem_cons_self _ _)
    simp only [mass,List.bind_cons,List.length_append,List.length_cons,List.filter_cons] at h ⊢
    split <;> split <;> split <;>
      simp_all only [List.length_cons,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] <;>
      cases hx : pin x <;> simp [hx] at * <;> omega

theorem cost {θ : Q → V → A} {vs : List V} (hs : ∀ p v, θ p v * θ p v = 0)
    (hv : vs.length = 2*k) (D : List Q) (hk : k ≤ D.length) (hd : ∀ p, p ∈ D)
    (L : List α) (c : α → List V) (d : α → List Q) (pin bad : α → Bool)
    (hc : ∀ x ∈ L, pin x = false → c x = vs)
    (hp : ∀ x ∈ L, pin x = true → 2 ≤ (d x).length ∧ ((d x).length = 2 → bad x = true))
    (hn : prod (L.map (valAt θ c d)) ≠ 0) :
    3*L.length ≤ mass L d + limit D.length k + D.length + (L.filter bad).length := by
  have he : ∀ x ∈ L, pin x = false → 1 ≤ (d x).length := by
    intro x hx h
    cases e : d x with
    | nil =>
      exfalso; apply hn; apply prod_eq_zero _ _ _ hx
      unfold valAt; rw [hc x hx h,e]; exact sum_ones _ vs hv
    | cons => simp
  let T := fun n => L.filter fun x => !pin x && decide ((d x).length ≤ n)
  have ht : ∀ n, ∀ x ∈ T n, (d x).length ≤ n := by
    intro n x hx; exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).2
  have htn : ∀ n, prod ((T n).map fun x => P vs (block θ (d x))) ≠ 0 := by
    intro n
    have e : (T n).map (valAt θ c d) = (T n).map fun x => P vs (block θ (d x)) := by
      apply List.map_congr_left; intro x hx
      obtain ⟨hl,he⟩ := List.mem_filter.mp hx
      unfold valAt; rw [hc x hl (by simpa using (Bool.and_eq_true_iff.mp he).1)]
    rw [←e]; intro hz
    apply hn
    rw [prod_filter _ (fun x => !pin x && decide ((d x).length ≤ n))]
    exact (congrArg (fun t => t * _) hz).trans (zero_mul _)
  have h1 := single_bound hs hv D hd d _ (ht 1) (htn 1)
  have h2 := short_bound hs hv D hk hd d _ (ht 2) (htn 2)
  exact Nat.le_trans (units L d pin bad hp he)
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h2 _) h1) _)
end Boundary
