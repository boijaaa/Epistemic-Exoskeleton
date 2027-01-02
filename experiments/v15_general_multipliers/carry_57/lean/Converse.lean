import Assemble
import Representatives
namespace Pairing
open Multiplication Coverage BoundaryBridge Reduction Boundary
variable {f : Table} {R : Blocks} {p0 : Pos} {P : Ren 10} {D : Ren 12}
theorem into_word (hg : Groups f R) (hr : RigidNames p0 f)
    (width : ∀ r, count R r < 12)
    (plan : emit f P D R sourceList targetList) :
    ∃ w, w.length = 184 ∧ Check.goal12 w := by
  obtain ⟨w,cw,hs,ht⟩ := plan
  let lab := label f P D
  let g := fun x => w (lab x)
  have mem : ∀ x, lab x ∈ R := fun x => hg.mem _
  have aux : ∀ x, (lab x).1 = P.back x.1 := fun x => hg.same _
  have fixed : ∀ a ∈ R, g (w a) = w a := fun a h => congrArg w (cw _ h)
  have same (x : Cell) : (g x).1 = x.1 := by
    have he : P.back (g x).1 = P.back x.1 :=
      (aux (g x)).symm.trans ((congrArg Prod.fst (cw _ (mem x))).trans (aux x))
    exact (P.right _).symm.trans ((congrArg P.go he).trans (P.right _))
  have idem : ∀ x, g (g x) = g x := fun x => fixed _ (mem x)
  have wide (r : Row) : ∃ i : Pos, g (r,i) ≠ (r,i) := by
    apply Classical.byContradiction
    intro h
    have he (i : Pos) : g (r,i) = (r,i) := Classical.byContradiction (fun e => h ⟨i,e⟩)
    have ge : (digits 12).length ≤ (restricted R [P.back r]).length := by
      apply cards (f:=fun i => lab (r,i)) (digits_nodup _)
      · intro i _ j _ e
        exact congrArg Prod.snd ((he _).symm.trans ((congrArg w e).trans (he _)))
      · intro i _
        exact Twenty.mem_row.mpr ⟨mem _,aux _⟩
    rw [digits_length] at ge
    exact Nat.not_le_of_lt (width _) ge
  have rig : ∀ σ : Pos → Row → Row, (∀ r, σ (D.go p0) r = r) →
      (∀ p r t, σ p r = σ p t → r = t) →
      (∀ x : Cell, σ x.2 x.1 = σ (g x).2 (g x).1) → ∀ p r, σ p r = r := by
    intro σ h0 hi hf
    let τ := fun p r => P.back (σ (D.go p) (P.go r))
    have e : ∀ p r, τ p r = r := by
      apply hr
      · intro r; simp [τ,h0,P.left]
      · intro p r t h
        have hx := congrArg P.go h
        simp only [τ,P.right] at hx
        have hh := congrArg P.back (hi _ _ _ hx)
        simpa only [P.left] using hh
      · intro r i j he
        have eq : g (P.go r,D.go i) = g (P.go r,D.go j) := by
          simp only [g,lab,label,P.left,D.left,he]
        apply congrArg P.back
        exact (hf (P.go r,D.go i)).trans (by rw [eq]; exact (hf (P.go r,D.go j)).symm)
    intro p r
    have hh := congrArg P.go (e (D.back p) (P.back r))
    simpa only [τ,P.right,D.right] using hh
  apply Representatives.realize (G:=57) (m:=10) (b:=12) (by decide) (by decide)
    g (D.go p0) same idem wide rig
  let L := (Recipe.scenes 12 10 (by decide) (by decide)).filter (fun x => decide (g x = x))
  have nd : (R.map w).Nodup := map_nd hg.nodup
    fun a ha b hb e => (cw a ha).symm.trans ((congrArg lab e).trans (cw b hb))
  have h : L.Perm (R.map w) := by
    apply Recipe.perm_of_nodup _ nd
    · intro x
      constructor
      · intro hx
        have he : g x = x := of_decide_eq_true (List.mem_filter.mp hx).2
        exact List.mem_map.mpr ⟨_,mem x,he⟩
      · intro hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact List.mem_filter.mpr ⟨Recipe.scenes_all _ _ _ _ _,decide_eq_true (fixed a ha)⟩
    · exact (Recipe.scenes_nodup _ _ _ _).sublist (List.filter_sublist _)
  have hp : ((R.map w).map Prod.fst).Perm ((R.map w).map (fun x => dest x.1 x.2)) := by
    rw [List.map_map,List.map_map]
    exact hs.trans (arithmetic.1.trans ht.symm)
  have hl := hs.length_eq.trans arithmetic.2.1
  rw [List.length_map] at hl
  exact ⟨h.length_eq.trans ((List.length_map ..).trans hl),
    (h.map _).trans (hp.trans (h.symm.map _))⟩

def Has57 : Prop := ∃ (p : Pos) (f : Table) (R : Blocks),
  Groups f R ∧ RigidNames p f ∧ R.length = 57

theorem realize57 (hg : Groups f R) (hr : RigidNames p0 f) (sz : R.length = 57) :
    ∃ w, w.length = 184 ∧ Check.goal12 w := by
  obtain ⟨T,ht,hc⟩ := Boundary.profile (h:=6) rfl (by decide) hg hr (by omega)
  obtain ⟨P,D,h⟩ := assemble hg hr ht hc
  apply into_word hg hr _ h
  intro r
  have hm := List.mem_map_of_mem (count R) (ht.mem_iff.mpr (mem_digits _ r))
  change T.map (count R) = [6,6,6,6,6,6,6,5,5,5] at hc
  rw [hc] at hm; simp at hm; omega

theorem iff184 : Shortest Check.goal12 184 ↔ Has57 := by
  constructor
  · rintro ⟨_,w,hw,ok⟩
    obtain ⟨p,f,R,_,hg,hr,sz,_⟩ := Boundary.at12 w ok hw
    exact ⟨p,f,R,hg,hr,sz⟩
  · rintro ⟨p,f,R,hg,hr,sz⟩
    exact ⟨fun w h => CarryBounds.lower10 12 (by decide) w h,realize57 hg hr sz⟩

theorem iff185 : Shortest Check.goal12 185 ↔ ¬Has57 := by
  constructor
  · intro h t
    obtain ⟨w,hl,ok⟩ := (iff184.mpr t).2
    have := h.1 w ok
    omega
  · intro h
    obtain ⟨n,hn,c⟩ := Check.endpoints
    rcases c with rfl|rfl
    · exact (h (iff184.mp hn)).elim
    · exact hn
#print axioms realize57
#print axioms iff184
#print axioms iff185
end Pairing
