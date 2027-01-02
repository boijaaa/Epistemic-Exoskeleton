import LocalBound
import Representatives

/- Hall's condition indexed just by target sets, at any multiplier m ≤ b.
   From a rigid partition satisfying these cuts we extract a word. -/
namespace Cut
open Multiplication Coverage BoundaryBridge Pairing
variable {b m : Nat}
abbrev Cell (m b : Nat) := Fin m × Fin b
variable {f : Cell m b → Cell m b} {R : List (Cell m b)}

def within (f : Cell m b → Cell m b) (N : Fin m → Fin b → Fin m)
    (S : Fin m → Prop) (x : Cell m b) :=
  ∀ p, hit f x p → S (N x.1 p)
def capacity (f : Cell m b → Cell m b) (R : List (Cell m b))
    (N : Fin m → Fin b → Fin m) :=
  ∀ S : Fin m → Prop, cnt R (within f N S) ≤ cnt R (fun x => S x.1)

theorem assign [Nonempty (Cell m b)] (hg : Groups f R)
    {N : Fin m → Fin b → Fin m} (cap : capacity f R N) :
    ∃ w : Cell m b → Cell m b, (∀ x ∈ R, f (w x) = x) ∧
      (R.map (fun x => (w x).1)).Perm (R.map (fun x => N (w x).1 (w x).2)) := by
  let E := fun x y : Cell m b => ∃ p, hit f x p ∧ N x.1 p = y.1
  have hh : hall R R E := by
    intro q
    let S := fun r => ∃ x ∈ R, q x ∧ ∃ p, hit f x p ∧ N x.1 p = r
    refine Nat.le_trans (cnt_le ?_) (Nat.le_trans (cap S) (cnt_le ?_))
    · exact fun x hx h p hp => ⟨x,hx,h,p,hp,rfl⟩
    · exact fun _ _ h => h
  obtain ⟨u,hu⟩ := marriage _ _ hg.nodup E hh
  have hp : (R.map u).Perm R := by
    apply Recipe.perm_of_nodup (map_nd hg.nodup hu.2) hg.nodup
    intro y
    rw [List.mem_map]
    exact ⟨fun ⟨x,hx,e⟩ => e ▸ (hu.1 x hx).1,
      surjective_of_injective R hg.nodup u (fun x hx => (hu.1 x hx).1) hu.2 y⟩
  let w := fun x : Cell m b => if h : x ∈ R then
      (x.1,Classical.choose (show ∃ p, hit f x p ∧ N x.1 p = (u x).1 from (hu.1 x h).2))
    else x
  have eq (x) (hx : x ∈ R) : f (w x) = x ∧ (w x).1 = x.1 ∧ N (w x).1 (w x).2 = (u x).1 := by
    have t := Classical.choose_spec (show ∃ p, hit f x p ∧ N x.1 p = (u x).1 from (hu.1 x hx).2)
    unfold w;rw [dif_pos hx];exact ⟨t.1,rfl,t.2⟩
  refine ⟨w,fun x h => (eq x h).1,?_⟩
  have h := hp.symm.map Prod.fst
  rw [List.map_map] at h
  exact (List.Perm.of_eq (List.map_congr_left fun x hx => (eq x hx).2.1)).trans
    (h.trans (List.Perm.of_eq (List.map_congr_left fun x hx => (eq x hx).2.2.symm)))

theorem realize (hm : 0<m) (hb : m ≤ b) {p0 : Fin b}
    (hg : Groups f R) (hr : RigidNames p0 f)
    (small : ∀ r : Fin m, (restricted R [r]).length < b)
    (cap : capacity f R (times b m hm hb).next) :
    ∃ w, w.length = 1+2*m*b-R.length ∧ EnoughByAnswer (times b m hm hb) ⟨0,hm⟩ w := by
  letI : Nonempty (Cell m b) := ⟨(⟨0,hm⟩,p0)⟩
  obtain ⟨w,hw,bal⟩ := assign hg cap
  let g := fun x => w (f x)
  have fix (x) (h : x ∈ R) : g (w x) = w x := congrArg w (hw _ h)
  have same (x) : (g x).1 = x.1 :=
    (hg.same _).symm.trans ((congrArg Prod.fst (hw _ (hg.mem x))).trans (hg.same _))
  have wide (r : Fin m) : ∃ p, g (r,p) ≠ (r,p) := by
    apply Classical.byContradiction
    intro no
    have he (i : Fin b) : g (r,i) = (r,i) := Classical.byContradiction (fun e => no ⟨i,e⟩)
    have hl : (digits b).length ≤ (restricted R [r]).length := by
      apply cards (f:=fun i => f (r,i)) (digits_nodup b)
      · intro i _ j _ e
        exact congrArg Prod.snd ((he _).symm.trans ((congrArg w e).trans (he _)))
      · intro i _;exact Twenty.mem_row.mpr ⟨hg.mem _,hg.same _⟩
    rw [digits_length] at hl
    exact Nat.not_le_of_lt (small r) hl
  apply Representatives.realize hm hb g p0 same (fun x => fix _ (hg.mem x)) wide
  · intro σ h0 hi hf
    apply hr σ h0 hi
    intro r i j hij
    have e : g (r,i) = g (r,j) := congrArg w hij
    exact (hf (r,i)).trans (by rw [e];exact (hf (r,j)).symm)
  · let L := (Recipe.scenes b m hm hb).filter (fun x => decide (g x = x))
    have nd : (R.map w).Nodup := map_nd hg.nodup
      fun a ha c hc e => (hw a ha).symm.trans ((congrArg f e).trans (hw c hc))
    have h : L.Perm (R.map w) := by
      apply Recipe.perm_of_nodup _ nd
      · intro x
        constructor
        · intro hx
          have he : g x = x := of_decide_eq_true (List.mem_filter.mp hx).2
          exact List.mem_map.mpr ⟨_,hg.mem x,he⟩
        · intro hx
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
          exact List.mem_filter.mpr ⟨Recipe.scenes_all _ _ _ _ _,decide_eq_true (fix a ha)⟩
      · exact (Recipe.scenes_nodup _ _ _ _).sublist (List.filter_sublist _)
    refine ⟨h.length_eq.trans (List.length_map ..),(h.map _).trans (List.Perm.trans ?_ (h.symm.map _))⟩
    rw [List.map_map,List.map_map]
    exact bal

#print axioms assign
#print axioms realize
end Cut
