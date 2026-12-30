import Greedy
import DigitLift

/-!
v0.15 §4. 位置の任意の置換 D に対して、代表を返す写像と
各組の名前の一意性を構成する。代表は基準組の旧位置か自由組の大きい端。
-/
set_option autoImplicit false
open DigitLift
open scoped Classical
namespace Greedy

variable {a b m r p i : Nat}

noncomputable def rep (a b r p : Nat) :=
  if Start a b r p then p else if Ends a b r p then p+gap r else anchorPos a r

theorem rep_start (h : Start a b r i) : rep a b r i = i := if_pos h
theorem rep_end (h : Ends a b r i) : rep a b r i = i+gap r := by
  simp only [rep,if_neg (fun hs => disjoint hs h),if_pos h]

theorem rep_anchor (h : Anchor a b r i) : rep a b r i = anchorPos a r := by
  simp only [rep,if_neg h.1,if_neg h.2]

theorem pos_anchor (ha : m ≤ a) (hr : r < m) : Anchor a b r (anchorPos a r) := by
  unfold anchorPos
  split
  · exact anchor_zero ha hr
  · exact anchor_old ha hr (by omega)

theorem rep_kind (a b r p : Nat) :
    rep a b r p = anchorPos a r ∨ Start a b r (rep a b r p) := by
  by_cases hs : Start a b r p
  · rw [rep_start hs]; exact Or.inr hs
  by_cases he : Ends a b r p
  · rw [rep_end he]; exact Or.inr he.2
  exact Or.inl (rep_anchor ⟨hs,he⟩)

theorem rep_iff (ha : m ≤ a) (hr : r < m) (hi : i < b) :
    rep a b r i = i ↔ i=anchorPos a r ∨ (a≤i ∧ (i-a)%2=r%2) := by
  constructor
  · intro h
    have hk := rep_kind a b r i
    rw [h] at hk
    exact hk.imp id (fun e => ⟨e.1,e.2.2⟩)
  · rintro (rfl | ⟨h,h'⟩)
    · exact rep_anchor (pos_anchor ha hr)
    · exact rep_start ⟨h,hi,h'⟩

theorem rep_lt (ha : m ≤ a) (hb : a ≤ b) (hr : r < m) (p : Nat) : rep a b r p < b := by
  rcases rep_kind a b r p with h | h
  · rw [h]
    exact Nat.lt_of_lt_of_le (anchor_position ha hr).1 hb
  · exact h.2.1

theorem rep_idem (ha : m ≤ a) (hb : a ≤ b) (hr : r < m) (p : Nat) :
    rep a b r (rep a b r p) = rep a b r p :=
  (rep_iff ha hr (rep_lt ha hb hr p)).mpr ((rep_kind a b r p).imp id (fun e => ⟨e.1,e.2.2⟩))

theorem rep_pair (ha : m ≤ a) (hr : r < m) (hi : Start a b r i) (hr2 : 2 ≤ r) :
    rep a b r i = rep a b r (i-gap r) := by
  rw [rep_start hi, rep_end (ends_of_start ha hr hi hr2).2.2, Nat.sub_add_cancel]
  have := gap_lt hr2
  have := hi.1
  omega

theorem rigid_fin (hm : 2 ≤ m) (ha : m ≤ a) (hb : a ≤ b)
    (σ : Fin b → Fin m → Fin m)
    (anchor : ∀ r, σ ⟨0,by omega⟩ r = r)
    (different : ∀ p r t, σ p r = σ p t → r = t)
    (same : ∀ (r : Fin m) (i j : Fin b), rep a b r.val i.val = rep a b r.val j.val →
            σ i r = σ j r) :
    ∀ p r, σ p r = r := by
  let name := fun r i : Nat =>
    if h : r < m ∧ i < b then (σ ⟨i,h.2⟩ ⟨r,h.1⟩).val else 0
  have eq : ∀ (r i : Nat) (hr : r < m) (hi : i < b), name r i = (σ ⟨i,hi⟩ ⟨r,hr⟩).val := by
    intro r i hr hi
    exact dif_pos ⟨hr,hi⟩
  have bound : ∀ r < m, ∀ i < b, name r i < m := by
    intro r hr i hi
    rw [eq r i hr hi]
    exact Fin.isLt _
  have diff : ∀ p < b, ∀ r < m, ∀ s < m, name r p = name s p → r = s := by
    intro p hp r hr s hs h
    rw [eq r p hr hp,eq s p hs hp] at h
    exact congrArg Fin.val (different _ _ _ (Fin.ext h))
  have fix : ∀ r < m, ∀ p < b, ¬ Start a b r p → ¬ Ends a b r p → name r p = r := by
    intro r hr p hp h1 h2
    rw [eq r p hr hp,same _ _ ⟨0,by omega⟩ ((rep_anchor ⟨h1,h2⟩).trans
      (rep_anchor (anchor_zero ha hr)).symm),anchor]
  have pair : ∀ r < m, ∀ i, Start a b r i → 2 ≤ r → name r i = name r (i-gap r) := by
    intro r hr i hi hr2
    rw [eq r i hr hi.2.1,eq r (i-gap r) hr (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi.2.1)]
    exact congrArg Fin.val (same _ _ _ (rep_pair ha hr hi hr2))
  intro p r
  have h := rigid hm ha hb name bound diff fix pair r.val r.isLt p.val p.isLt
  rw [eq _ _ r.isLt p.isLt] at h
  exact Fin.ext h

theorem owner (hm : 2 ≤ m) (ha : m ≤ a) (hb : a ≤ b) {D : Nat → Nat}
    (hd : DigitLift.Permutes b D) :
    ∃ (f : Fin m × Fin b → Fin m × Fin b) (anchor : Fin b),
      (∀ x, (f x).1 = x.1) ∧ (∀ x, f (f x) = f x) ∧
      (∀ r : Fin m, ∃ p : Fin b, f (r,p) ≠ (r,p)) ∧
      (∀ (r : Fin m) (i : Nat) (hi : i < b),
        let x : Fin m × Fin b := (r,⟨D i,hd.1 i hi⟩)
        f x = x ↔ i = DigitLift.anchorPos a r.val ∨ (a ≤ i ∧ (i-a)%2 = r.val%2)) ∧
      (∀ σ : Fin b → Fin m → Fin m, (∀ r, σ anchor r = r) →
        (∀ p r t, σ p r = σ p t → r = t) →
        (∀ x : Fin m × Fin b, σ x.2 x.1 = σ (f x).2 (f x).1) → ∀ p r, σ p r = r) := by
  let e : Fin b → Fin b := fun i => ⟨D i.val,hd.1 _ i.isLt⟩
  have inj : ∀ i j, e i = e j → i = j :=
    fun i j h => Fin.ext (hd.2.1 _ _ i.isLt j.isLt (congrArg Fin.val h))
  have onto : ∀ p, ∃ i, e i = p := by
    intro p
    obtain ⟨i,hi,hp⟩ := hd.2.2 _ p.isLt
    exact ⟨⟨i,hi⟩,Fin.ext hp⟩
  obtain ⟨g,eg⟩ := Classical.axiomOfChoice onto
  have ge : ∀ i, g (e i) = i := fun i => inj _ _ (eg (e i))
  let R : Fin m → Fin b → Fin b := fun r i => ⟨rep a b r.val i.val,rep_lt ha hb r.isLt _⟩
  let f := fun x : Fin m × Fin b => (x.1,e (R x.1 (g x.2)))
  have fe : ∀ r i, f (r,e i) = (r,e (R r i)) := by
    intro r i
    simp only [f,ge]
  refine ⟨f, e ⟨0,by omega⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r,p⟩
    obtain ⟨i,rfl⟩ := onto p
    have ir : R r (R r i) = R r i := Fin.ext (rep_idem ha hb r.isLt _)
    simp only [f,ge,ir]
  · intro r
    let i : Fin b := if r.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    refine ⟨e i, ?_⟩
    intro h
    rw [fe] at h
    have x : rep a b r.val i.val = i.val := congrArg Fin.val (inj _ _ (congrArg Prod.snd h))
    have y := (rep_iff ha r.isLt i.isLt).mp x
    have := r.isLt
    by_cases hz : r.val = 0 <;> simp [i,hz,anchorPos] at y <;> omega
  · intro r i hi
    change f (r,e ⟨i,hi⟩) = (r,e ⟨i,hi⟩) ↔ _
    rw [fe,← rep_iff ha r.isLt hi]
    constructor
    · intro h
      exact congrArg Fin.val (inj _ _ (congrArg Prod.snd h))
    · intro h
      have he : R r ⟨i,hi⟩ = ⟨i,hi⟩ := Fin.ext h
      rw [he]
  · intro σ h0 hi hs p r
    obtain ⟨i,rfl⟩ := onto p
    refine rigid_fin hm ha hb (fun j => σ (e j)) h0 (fun _ => hi _) ?_ i r
    intro t j l h
    have hj := hs (t,e j)
    have hl := hs (t,e l)
    have hr : R t j = R t l := Fin.ext h
    rw [fe,hr] at hj
    rw [fe] at hl
    exact hj.trans hl.symm

#print axioms owner
end Greedy
