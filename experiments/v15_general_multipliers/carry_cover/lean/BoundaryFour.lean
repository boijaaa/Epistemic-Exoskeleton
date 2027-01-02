import BoundaryTwenty

/-! Incidences in selected rows, and the free pairs left after anchoring
    four pure rows at an appropriate digit. -/
namespace Boundary
open Multiplication BoundaryBridge
variable {b m : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
    {R : List (Fin m × Fin b)}

theorem hits (hg : Groups f R) (S : List (Fin m)) (hs : S.Nodup) (p : Fin b) :
    ((restricted R S).filter fun ρ => decide (p ∈ cells f ρ)).length = S.length := by
  let A := (restricted R S).filter fun ρ => decide (p ∈ cells f ρ)
  have hA : A.Nodup :=
    (hg.nodup.sublist (show (restricted R S).Sublist R from List.filter_sublist _)).sublist
      (List.filter_sublist _)
  have herr : ∀ ρ ∈ A, f (ρ.1,p) = ρ := by
    intro ρ hρ
    have h : p ∈ cells f ρ := of_decide_eq_true (List.mem_filter.mp hρ).2
    exact of_decide_eq_true (List.mem_filter.mp h).2
  have h1 : (A.map Prod.fst).length ≤ S.length := by
    apply length_le_of_subset
    · show List.Pairwise _ (List.map _ _)
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hA
      intro x y hx hy hne he
      have h := herr _ hx
      rw [he] at h
      exact hne (h.symm.trans (herr _ hy))
    · intro r hr
      obtain ⟨ρ,hρ,rfl⟩ := List.mem_map.mp hr
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hρ).1).2
  have h2 : S.length ≤ (A.map Prod.fst).length := by
    apply length_le_of_subset _ _ hs
    intro r hr
    refine List.mem_map.mpr ⟨f (r,p),List.mem_filter.mpr ⟨?_,?_⟩,hg.same _⟩
    · refine List.mem_filter.mpr ⟨hg.mem _,decide_eq_true ?_⟩
      rw [hg.same]; exact hr
    · apply decide_eq_true
      refine List.mem_filter.mpr ⟨mem_digits _ _,decide_eq_true ?_⟩
      rw [hg.same]
  rw [List.length_map] at h1 h2
  exact Nat.le_antisymm h1 h2

/-- Expand the digit list one digit at a time. -/
private theorem grow {α β : Type} (p : β) (Q : List β) (test : α → β → Bool) (L : List α) :
    (L.bind fun a => (p::Q).filter (test a)).length =
      (L.bind fun a => Q.filter (test a)).length + (L.filter fun a => test a p).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.bind_cons,List.length_append,List.filter_cons] at ih ⊢
    cases h : test a p <;> simp only [h,Bool.false_eq_true,if_false,if_true,List.length_cons] <;>
      omega

theorem total (hg : Groups f R) (S : List (Fin m)) (hs : S.Nodup) :
    ((restricted R S).bind (cells f)).length = S.length * b := by
  let test := fun (ρ : Fin m × Fin b) (p : Fin b) => decide (f (ρ.1,p) = ρ)
  let L := restricted R S
  have hp : ∀ p, (L.filter fun a => test a p).length = S.length := by
    intro p
    rw [← hits hg S hs p]
    apply congrArg List.length
    apply List.filter_congr
    intro ρ _
    apply decide_eq_decide.mpr
    exact ⟨fun h => List.mem_filter.mpr ⟨mem_digits _ _, decide_eq_true h⟩,
      fun h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  have hall : ∀ Q : List (Fin b), (L.bind fun a => Q.filter (test a)).length = S.length * Q.length := by
    intro Q
    induction Q with
    | nil => simp
    | cons p Q ih =>
      rw [grow,ih,hp,List.length_cons,Nat.mul_succ]
  have h := hall (digits b)
  rw [digits_length] at h
  exact h

theorem C4 (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (T : List (Fin m)) (ht : T.Nodup) (hlen : T.length = 4) :
    (restricted R T).length ≤ 2*b+1 := by
  have := parity_subset hg hR ht (k:=2) hlen 1 (by omega)
  omega

/-- Count at most one unit per group, an additional unit for each pair
    away from the anchor, and one for each group meeting the anchor.
    An anchored singleton saves a unit. -/
private theorem pair_cost (f : Fin m × Fin b → Fin m × Fin b) (p : Fin b)
    (L : List (Fin m × Fin b)) (h : ∀ ρ ∈ L, (cells f ρ).length ≤ 2) :
    (L.bind (cells f)).length +
        (L.filter fun ρ => decide (p ∈ cells f ρ) && decide ((cells f ρ).length ≤ 1)).length ≤
      L.length + (L.filter fun ρ => !decide (p ∈ cells f ρ) && decide ((cells f ρ).length = 2)).length +
        (L.filter fun ρ => decide (p ∈ cells f ρ)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (List.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.bind_cons,List.length_append,List.length_cons,List.filter_cons]
    by_cases hin : p ∈ cells f a <;> by_cases h2 : (cells f a).length = 2
    · have h1 : ¬(cells f a).length ≤ 1 := by omega
      simp only [decide_eq_true hin,decide_eq_true h2,decide_eq_false h1,
        Bool.and_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_true,if_false,List.length_cons]
      omega
    · have h1 : (cells f a).length ≤ 1 := by omega
      simp only [decide_eq_true hin,decide_eq_false h2,decide_eq_true h1,
        Bool.and_true,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_true,if_false,List.length_cons]
      omega
    · simp only [decide_eq_false hin,decide_eq_true h2, Bool.false_and,
        Bool.and_true,Bool.not_false,Bool.and_false,Bool.false_eq_true,if_true,if_false,List.length_cons]
      omega
    · simp only [decide_eq_false hin,decide_eq_false h2,Bool.false_and,
        Bool.and_true,Bool.not_false,Bool.and_false,Bool.false_eq_true,if_true,if_false,List.length_cons]
      omega

private theorem no_singles {α β : Type} (L : List α) (d : α → List β)
    (h : ∀ a ∈ L, 2 ≤ (d a).length) : 2*L.length ≤ (L.bind d).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (List.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.bind_cons,List.length_append]
    omega

theorem four_pairs (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (T : List (Fin m)) (ht : T.Nodup) (hlen : T.length = 4) (hpure : ∀ r ∈ T, Pure f R r) :
    ∃ p : Fin b, 2*b ≤ (((restricted R T).filter fun ρ =>
      !decide (p ∈ cells f ρ) && decide ((cells f ρ).length = 2))).length + 4 := by
  have hm := total hg T ht
  rw [hlen] at hm
  have hc := C4 hb hg hR T ht hlen
  have hp : ∀ ρ ∈ restricted R T, (cells f ρ).length ≤ 2 := by
    intro ρ hρ
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hρ
    exact hpure ρ.1 (of_decide_eq_true h2) ρ h1 rfl
  by_cases he : ∃ ρ ∈ restricted R T, (cells f ρ).length ≤ 1
  · obtain ⟨ρ,hρ,hsmall⟩ := he
    refine ⟨ρ.2,?_⟩
    have hhit : ρ.2 ∈ cells f ρ :=
      List.mem_filter.mpr ⟨mem_digits _ _,decide_eq_true (hg.fixed ρ (List.mem_filter.mp hρ).1)⟩
    have h0 : 0 < ((restricted R T).filter fun σ =>
        decide (ρ.2 ∈ cells f σ) && decide ((cells f σ).length ≤ 1)).length := by
      have hmem : ρ ∈ ((restricted R T).filter fun σ =>
          decide (ρ.2 ∈ cells f σ) && decide ((cells f σ).length ≤ 1)) :=
        List.mem_filter.mpr ⟨hρ,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hhit,decide_eq_true hsmall⟩⟩
      exact List.length_pos_of_mem hmem
    have he := pair_cost f ρ.2 _ hp
    rw [hits hg T ht,hlen] at he
    omega
  · refine ⟨p0,?_⟩
    have hb' := no_singles (restricted R T) (cells f) (by
      intro a ha
      have h : ¬ (cells f a).length ≤ 1 := fun hx => he ⟨a,ha,hx⟩
      omega)
    have hn := pair_cost f p0 _ hp
    rw [hits hg T ht,hlen] at hn
    omega

#print axioms total
#print axioms C4
#print axioms four_pairs
end Boundary
