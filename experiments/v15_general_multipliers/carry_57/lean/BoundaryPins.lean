import BoundaryBridge

/-! Subset bounds, pure rows, and choice of pinned groups. -/
namespace BoundaryBridge
open Multiplication
variable {b m : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
    {R : List (Fin m × Fin b)} {S : List (Fin m)}

/-- At most one fixed group per selected row contains the anchor digit. -/
theorem anchor_count (hg : Groups f R) (p0 : Fin b) (S : List (Fin m)) :
    (restricted R S).length ≤ (free f R p0 S).length + S.length := by
  let L := restricted R S
  have h1 := filter_length (fun ρ => decide (f (ρ.1, p0) = ρ)) L
  have h2 : ((L.filter fun ρ => decide (f (ρ.1, p0) = ρ)).map Prod.fst).length ≤ S.length := by
    apply length_le_of_subset
    · show List.Pairwise _ (List.map _ _)
      rw [List.pairwise_map]
      have hu : L.Nodup := hg.nodup.sublist (List.filter_sublist _)
      have h3 : (L.filter fun ρ => decide (f (ρ.1, p0) = ρ)).Nodup :=
        hu.sublist (List.filter_sublist _)
      refine List.Pairwise.imp_of_mem ?_ h3
      intro a b ha hb hab h4
      have h5 := of_decide_eq_true (List.mem_filter.mp ha).2
      have h6 := of_decide_eq_true (List.mem_filter.mp hb).2
      rw [h4] at h5
      exact hab (h5.symm.trans h6)
    · intro r hr
      obtain ⟨ρ,hρ,rfl⟩ := List.mem_map.mp hr
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hρ).1).2
  rw [List.length_map] at h2
  change L.length ≤ (L.filter fun ρ => !decide (f (ρ.1,p0) = ρ)).length + S.length
  omega

/-- The parity proof restricted to an arbitrary even set of names. -/
theorem parity_subset (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) {k : Nat} (hlen : S.length = 2*k) (i : Nat) (hi : i < b) :
    (restricted R S).length < 2*k + 2^i + (b-1-i)*k := by
  have h1 := anchor_count hg p0 S
  have hL := List.length_erase_of_mem (mem_digits b p0)
  rw [digits_length] at hL
  apply Classical.byContradiction
  intro hc
  obtain ⟨σ, h0, hinj, hf, p, r, hne⟩ := other_naming hg S hs hlen p0
    ((digits b).erase p0) ((digits_nodup b).erase _)
    (fun q => by
      by_cases h : q = p0
      · exact Or.inl h
      · exact Or.inr ((List.mem_erase_of_ne h).mpr (mem_digits b q)))
    i (by omega) (by rw [hL]; omega)
  exact hne (hR σ h0 hinj hf p r)

theorem C2 (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) (hlen : S.length = 2) :
    (restricted R S).length ≤ b+1 := by
  have hp := p0.isLt
  have := parity_subset hg hR hs (k := 1) hlen 0 (by omega)
  omega

theorem C8 (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) (hlen : S.length = 8) :
    (restricted R S).length < 4*b := by
  have := parity_subset hg hR hs (k := 4) hlen 2 (by omega)
  omega

private theorem bind_length_bound {α β : Type} (L : List α) (g : α → List β)
    (n : Nat) (h : ∀ a ∈ L, (g a).length ≤ n) : (L.bind g).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.bind_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- Cover all selected cells by their groups. -/
theorem capacity (hg : Groups f R) (hs : S.Nodup) (n : Nat)
    (h : ∀ ρ ∈ restricted R S, (cells f ρ).length ≤ n) :
    S.length * b ≤ (restricted R S).length * n := by
  let g := fun ρ : Fin m × Fin b => (cells f ρ).map (fun q => (ρ.1,q))
  have h1 := bind_length_bound (restricted R S) g n (by
    intro ρ hρ
    unfold g
    rw [List.length_map]
    exact h ρ hρ)
  have h2 : (product S (digits b)).length ≤ ((restricted R S).bind g).length := by
    apply length_le_of_subset _ _ (product_nodup hs (digits_nodup b))
    intro x hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    refine List.mem_bind.mpr ⟨f x, List.mem_filter.mpr ⟨hg.mem _, decide_eq_true ?_⟩, ?_⟩
    · rw [hg.same]; exact hr
    · refine List.mem_map.mpr ⟨x.2, List.mem_filter.mpr ⟨hq, decide_eq_true ?_⟩, ?_⟩
      · rw [hg.same]
      · show ((f x).1,x.2) = x
        rw [hg.same]
  rw [product_length, digits_length] at h2
  exact Nat.le_trans h2 h1

theorem pureRows_le_seven (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) (hp : ∀ r ∈ S, Pure f R r) : S.length ≤ 7 := by
  by_cases small : S.length ≤ 7
  · exact small
  let T := S.take 8
  have hsub : T.Sublist S := List.take_sublist 8 S
  have hn := hs.sublist hsub
  have hl : T.length = 8 := by unfold T; rw [List.length_take]; omega
  have hu := C8 hb hg hR hn hl
  have hlow := capacity hg hn 2 (by
    intro ρ hρ
    obtain ⟨hρR,hρT⟩ := List.mem_filter.mp hρ
    exact hp ρ.1 (hsub.subset (of_decide_eq_true hρT)) ρ hρR rfl)
  rw [hl] at hlow
  omega

private def Single (f : Fin m × Fin b → Fin m × Fin b)
    (R : List (Fin m × Fin b)) (r : Fin m) : Prop :=
  ∀ ρ ∈ R, ρ.1 = r → (cells f ρ).length ≤ 1

private theorem single_unique (hb : 2 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    {r s : Fin m} (hr : Single f R r) (hs : Single f R s) : r = s := by
  by_cases eq : r = s
  · exact eq
  have hn : [r,s].Nodup := by simp [eq]
  have h1 := C2 hg hR hn rfl
  have h2 := capacity hg hn 1 (by
    intro ρ hρ
    obtain ⟨mem, md⟩ := List.mem_filter.mp hρ
    have mm : ρ.1 ∈ [r,s] := of_decide_eq_true md
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mm
    exact mm.elim (hr ρ mem) (hs ρ mem))
  rw [show [r,s].length = 2 by rfl] at h2
  omega

/-- Leave a row of singletons unpinned if present. Otherwise leave any
    pure row unpinned, or any row when there are no pure rows. -/
private theorem exception (hb : 2 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (hlen : 2 ≤ S.length) :
    ∃ r0 ∈ S, (∀ r ∈ S, Single f R r → r = r0) ∧
      ((∃ r ∈ S, Pure f R r) → Pure f R r0) := by
  by_cases hex : ∃ r ∈ S, Single f R r
  · obtain ⟨r,hr,h⟩ := hex
    refine ⟨r,hr,fun _ _ hx => single_unique hb hg hR hx h,?_⟩
    intro _ ρ hρ hrow
    have := h ρ hρ hrow
    omega
  · have vac : ∀ a, ∀ r ∈ S, Single f R r → r = a :=
      fun _ r hr h => (hex ⟨r,hr,h⟩).elim
    by_cases hp : ∃ r ∈ S, Pure f R r
    · obtain ⟨r,hr,h⟩ := hp
      exact ⟨r,hr,vac r,fun _ => h⟩
    · obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos (show 0 < S.length by omega)
      exact ⟨r,hr,vac r,fun h => (hp h).elim⟩

/-- Select a large group whenever possible. Only pure rows can require
    a pair. No anchor digit is imposed on this selection. -/
theorem pins (hb : 3 ≤ b) (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) (hlen : 2 ≤ S.length)
    (h3 : ∀ T : List (Fin m), T.Nodup → (∀ r ∈ T, Pure f R r) → T.length ≤ 3) :
    ∃ pin : Fin m × Fin b → Bool, ∃ r0 : Fin m,
      (∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true) ∧
      (∀ ρ ∈ restricted R S, pin ρ = true → 2 ≤ (cells f ρ).length) ∧
      (((restricted R S).filter fun ρ => pin ρ && decide ((cells f ρ).length = 2))).length ≤ 2 := by
  letI : ∀ r : Fin m, Decidable (Pure f R r) := fun _ => Classical.propDecidable _
  obtain ⟨r0,hr0,honly,hpure⟩ := exception (by omega) hg hR hlen
  have sel : ∀ r : Fin m, ∃ ρ : Fin m × Fin b, r ∈ S → r ≠ r0 →
      ρ ∈ R ∧ ρ.1 = r ∧ 2 ≤ (cells f ρ).length ∧
      ((cells f ρ).length = 2 → Pure f R r) := by
    intro r
    by_cases h : r ∈ S ∧ r ≠ r0
    · by_cases hp : Pure f R r
      · have ex : ∃ ρ ∈ R, ρ.1 = r ∧ 2 ≤ (cells f ρ).length := by
          apply Classical.byContradiction
          intro hn
          apply h.2
          apply honly r h.1
          intro ρ hρ hrow
          have : ¬ 2 ≤ (cells f ρ).length := fun ht => hn ⟨ρ,hρ,hrow,ht⟩
          omega
        obtain ⟨ρ,hρ,hrow,h2⟩ := ex
        exact ⟨ρ,fun _ _ => ⟨hρ,hrow,h2,fun _ => hp⟩⟩
      · have ex : ∃ ρ ∈ R, ρ.1 = r ∧ 3 ≤ (cells f ρ).length := by
          apply Classical.byContradiction
          intro hn
          apply hp
          intro ρ hρ hrow
          have : ¬ 3 ≤ (cells f ρ).length := fun ht => hn ⟨ρ,hρ,hrow,ht⟩
          omega
        obtain ⟨ρ,hρ,hrow,h3⟩ := ex
        exact ⟨ρ,fun _ _ => ⟨hρ,hrow,by omega,fun h2 => by omega⟩⟩
    · exact ⟨(r,p0),fun hr hn => (h ⟨hr,hn⟩).elim⟩
  obtain ⟨pick,hpick⟩ := Classical.axiomOfChoice sel
  let pin := fun ρ : Fin m × Fin b => decide (ρ.1 ≠ r0 ∧ pick ρ.1 = ρ)
  have pin_spec : ∀ ρ, pin ρ = true → ρ.1 ≠ r0 ∧ pick ρ.1 = ρ :=
    fun _ h => of_decide_eq_true h
  refine ⟨pin,r0,?_,?_,?_⟩
  · intro r hr hn
    have hx := hpick r hr hn
    refine ⟨pick r,hx.1,hx.2.1,?_⟩
    apply decide_eq_true
    rw [hx.2.1]
    exact ⟨hn,rfl⟩
  · intro ρ hρ hpin
    obtain ⟨hn,he⟩ := pin_spec ρ hpin
    have hr : ρ.1 ∈ S := of_decide_eq_true (List.mem_filter.mp hρ).2
    have hx := (hpick ρ.1 hr hn).2.2.1
    rwa [he] at hx
  · let T := S.filter fun r => decide (Pure f R r)
    have hT : T.Nodup := hs.sublist (List.filter_sublist _)
    have ple := h3 T hT
      (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    have limit : (T.erase r0).length ≤ 2 := by
      by_cases ht : 0 < T.length
      · obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos ht
        obtain ⟨hrS,hpr⟩ := List.mem_filter.mp hr
        have hv := hpure ⟨r,hrS,of_decide_eq_true hpr⟩
        have hr0T : r0 ∈ T := List.mem_filter.mpr ⟨hr0,decide_eq_true hv⟩
        rw [List.length_erase_of_mem hr0T]
        omega
      · rw [List.length_eq_zero.mp (by omega : T.length = 0)]
        simp
    let U := (restricted R S).filter fun ρ => pin ρ && decide ((cells f ρ).length = 2)
    have hU : U.Nodup :=
      (hg.nodup.sublist (show (restricted R S).Sublist R from List.filter_sublist _)).sublist
        (List.filter_sublist _)
    have aux : ∀ ρ ∈ U, pick ρ.1 = ρ ∧ ρ.1 ∈ T.erase r0 := by
      intro ρ hρ
      obtain ⟨hmem,h2⟩ := List.mem_filter.mp hρ
      have hr : ρ.1 ∈ S := of_decide_eq_true (List.mem_filter.mp hmem).2
      obtain ⟨hpin,he2⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨hn,he⟩ := pin_spec ρ hpin
      refine ⟨he, (List.Nodup.mem_erase_iff hT).mpr ⟨hn,
        List.mem_filter.mpr ⟨hr,decide_eq_true ?_⟩⟩⟩
      apply (hpick ρ.1 hr hn).2.2.2
      rw [he]
      exact of_decide_eq_true he2
    have hcount : (U.map Prod.fst).length ≤ (T.erase r0).length := by
      apply length_le_of_subset
      · show List.Pairwise _ (List.map _ _)
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hU
        intro a b ha hb hne eq
        exact hne ((aux _ ha).1.symm.trans ((congrArg pick eq).trans (aux _ hb).1))
      · intro r hr
        obtain ⟨ρ,hρ,rfl⟩ := List.mem_map.mp hr
        exact (aux ρ hρ).2
    rw [List.length_map] at hcount
    exact Nat.le_trans hcount limit

#print axioms C2
#print axioms C8
#print axioms pureRows_le_seven
#print axioms pins
end BoundaryBridge
