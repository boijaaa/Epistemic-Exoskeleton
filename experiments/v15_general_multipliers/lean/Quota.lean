import any_base
import DigitLift

/- §4. Transfer counts of the digit allocation to the fixed representatives
   in the finite list of scenes used by the multiplication machine. -/
namespace DigitLift
open Multiplication

private def coords {m b : Nat} (x : Fin m × Fin b) : Scene :=
  (x.1.val,x.2.val)

private theorem coords_inj {m b : Nat} {x y : Fin m × Fin b} (h : coords x = coords y) :
    x = y := by
  exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

/-- A list of distinct representatives of the multiplication machine has
    equal outgoing and incoming row multisets whenever its coordinates do. -/
private theorem pull_balance {m b : Nat} (hm : 0 < m) (hb : m ≤ b)
    {R : List (Fin m × Fin b)} {E : List Scene}
    (h : (R.map coords).Perm E) (he : balanced m b E) :
    (R.map Prod.fst).Perm (R.map (fun x => (times b m hm hb).next x.1 x.2)) := by
  apply List.perm_iff_count.mpr
  intro t
  have z := (he t.val t.isLt).symm
  unfold freq at z
  simp only [List.count_eq_countP,List.countP_map] at z ⊢
  rw [← h.countP_eq, ← h.countP_eq, List.countP_map, List.countP_map] at z
  refine Eq.trans ?_ (z.trans ?_)
  · apply List.countP_congr
    intro x _hx
    simp only [Function.comp_apply,beq_iff_eq]
    exact ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  · apply List.countP_congr
    intro x _hx
    simp only [Function.comp_apply,beq_iff_eq]
    exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

private theorem pull_fixed {m b : Nat} (hm : 0 < m) (hb : m ≤ b)
    (f : Fin m × Fin b → Fin m × Fin b) (E : List Scene)
    (hv : valid m b E) (hn : E.Nodup)
    (h : ∀ x : Fin m × Fin b, f x = x ↔ coords x ∈ E) :
    let R := (Recipe.scenes b m hm hb).filter (fun x => decide (f x = x))
    (R.map coords).Perm E := by
  let R := (Recipe.scenes b m hm hb).filter (fun x => decide (f x = x))
  have hr : R.Nodup := List.Pairwise.filter _ (Recipe.scenes_nodup b m hm hb)
  have nd : (R.map coords).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (coords_inj eq)) hr
  apply Recipe.perm_of_nodup nd hn
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (h x).mp (of_decide_eq_true (List.mem_filter.mp hx).2)
  · intro hp
    have e := hv p hp
    let x : Fin m × Fin b := (⟨p.1,e.1⟩,⟨p.2,e.2⟩)
    have eq : coords x = p := rfl
    apply List.mem_map.mpr
    refine ⟨x, List.mem_filter.mpr ⟨Recipe.scenes_all b m hm hb x, ?_⟩,eq⟩
    exact decide_eq_true ((h x).mpr (eq.symm ▸ hp))

/-- A representative selector with the fixed points of §4 has exactly the
    required quota; its fixed points have the same source and target counts. -/
theorem rep_quota {m a k : Nat} (hm : 0 < m) (ha : m ≤ a)
    (D : Nat → Nat) (hd : Permutes (a+m*(2*k)) D)
    (hD : ∀ r p, r<m → p<a+m*(2*k) →
      ((r,D p) ∈ extend m a k (fun s => s%2) (anchors m a) ↔
        p=anchorPos a r ∨ (a≤p ∧ (p-a)%2=r%2)))
    (f : Fin m × Fin (a+m*(2*k)) → Fin m × Fin (a+m*(2*k)))
    (fixes : ∀ (r : Fin m) (i : Nat) (hi : i < a+m*(2*k)),
      let x : Fin m × Fin (a+m*(2*k)) := (r,⟨D i,hd.1 i hi⟩)
      f x = x ↔ i = anchorPos a r.val ∨ (a ≤ i ∧ (i-a)%2 = r.val%2)) :
    let b := a+m*(2*k)
    let hb : m ≤ b := by omega
    let R := (Recipe.scenes b m hm hb).filter (fun x => decide (f x = x))
    R.length = m + m*(m*k) ∧
      (R.map Prod.fst).Perm (R.map (fun x => (times b m hm hb).next x.1 x.2)) := by
  let b := a+m*(2*k)
  have hb : m ≤ b := by unfold b; omega
  let E := extend m a k (fun s => s%2) (anchors m a)
  have h : ∀ x : Fin m × Fin b, f x = x ↔ coords x ∈ E := by
    rintro ⟨r,p⟩
    obtain ⟨i,hi,e⟩ := hd.2.2 p.val p.isLt
    have pe : p = (⟨D i,hd.1 i hi⟩ : Fin b) := Fin.ext e.symm
    subst p
    exact (fixes r i hi).trans (hD r.val i r.isLt hi).symm
  obtain ⟨hv,he,_⟩ := universal_counts hm ha k
  have hn : E.Nodup := nodup_extend hm ha k (fun _ _ => Nat.mod_lt _ (by omega))
    (nodup_anchors m a)
  have hr := pull_fixed hm hb f E hv hn h
  refine ⟨?_,pull_balance hm hb hr he⟩
  have l := hr.length_eq
  unfold E at l
  rwa [List.length_map,length_extend,length_anchors] at l

#print axioms rep_quota

theorem quota_of_list {m b : Nat} (hm : 0 < m) (hb : m ≤ b)
    (f : Fin m × Fin b → Fin m × Fin b) (E : List Scene)
    (hv : valid m b E) (hn : E.Nodup) (hb' : balanced m b E)
    (h : ∀ x : Fin m × Fin b, f x = x ↔ (x.1.val,x.2.val) ∈ E) :
    let R := (Recipe.scenes b m hm hb).filter (fun x => decide (f x = x))
    R.length = E.length ∧
      (R.map Prod.fst).Perm (R.map (fun x => (times b m hm hb).next x.1 x.2)) := by
  have hr := pull_fixed hm hb f E hv hn h
  exact ⟨by simpa using hr.length_eq, pull_balance hm hb hr hb'⟩
end DigitLift
