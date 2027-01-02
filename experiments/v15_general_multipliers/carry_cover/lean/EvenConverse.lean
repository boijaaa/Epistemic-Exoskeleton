import Representatives
import Profile
import CrossCheck
import EvenAssemble
namespace EvenTen
open Multiplication Coverage BoundaryBridge Pairing
variable {b : Nat} [Radix b]
variable {f : ((Row × Fin b) → (Row × Fin b))} {R : (List (Row × Fin b))} {p0 : (Fin b)} {P : Ren 10} {D : Ren b}
theorem into_word (hg : Groups f R) (hr : RigidNames p0 f)
    (width : ∀ r, size R r < b)
    (plan : emit f P D R (source (b/2)) (source (b/2))) :
    ∃ w, w.length = 15*b+4 ∧ EnoughByAnswer (times b 10 (by decide)
      (by have := big b; omega)) ⟨0,by decide⟩ w := by
  have bh := big b
  obtain ⟨w,cw,hs,ht⟩ := plan
  let lab := label f P D
  let g := fun x => w (lab x)
  have mem : ∀ x, lab x ∈ R := fun x => hg.mem _
  have aux : ∀ x, (lab x).1 = P.back x.1 := fun x => hg.same _
  have fixed : ∀ a ∈ R, g (w a) = w a := fun a h => congrArg w (cw _ h)
  have same (x : (Row × Fin b)) : (g x).1 = x.1 := by
    have he : P.back (g x).1 = P.back x.1 :=
      (aux (g x)).symm.trans ((congrArg Prod.fst (cw _ (mem x))).trans (aux x))
    exact (P.right _).symm.trans ((congrArg P.go he).trans (P.right _))
  have idem : ∀ x, g (g x) = g x := fun x => fixed _ (mem x)
  have wide (r : Row) : ∃ i : (Fin b), g (r,i) ≠ (r,i) := by
    apply Classical.byContradiction
    intro h
    have he (i : (Fin b)) : g (r,i) = (r,i) := Classical.byContradiction (fun e => h ⟨i,e⟩)
    have ge : (digits b).length ≤ (restricted R [P.back r]).length := by
      apply cards (f:=fun i => lab (r,i)) (digits_nodup _)
      · intro i _ j _ e
        exact congrArg Prod.snd ((he _).symm.trans ((congrArg w e).trans (he _)))
      · intro i _
        exact Twenty.mem_row.mpr ⟨mem _,aux _⟩
    rw [digits_length] at ge
    exact Nat.not_le_of_lt (width _) ge
  have rig : ∀ σ : (Fin b) → Row → Row, (∀ r, σ (D.go p0) r = r) →
      (∀ p r t, σ p r = σ p t → r = t) →
      (∀ x : (Row × Fin b), σ x.2 x.1 = σ (g x).2 (g x).1) → ∀ p r, σ p r = r := by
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
  rw [show 15*b+4 = 1 + 2*10*b - (5*b-3) by omega]
  apply Representatives.realize (G:=5*b-3) (m:=10) (b:=b) (by decide) (by omega)
    g (D.go p0) same idem wide rig
  let L := (Recipe.scenes b 10 (by decide) (by omega)).filter (fun x => decide (g x = x))
  have nd : (R.map w).Nodup := map_nd hg.nodup
    fun a ha bb hb e => (cw a ha).symm.trans ((congrArg lab e).trans (cw bb hb))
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
    exact hs.trans (ht.symm)
  have hl := hs.length_eq.trans (source_len b)
  rw [List.length_map] at hl
  exact ⟨h.length_eq.trans ((List.length_map ..).trans hl),
    (h.map _).trans (hp.trans (h.symm.map _))⟩


def Has (b : Nat) : Prop := ∃ (p : Fin b) (f : Row × Fin b → Row × Fin b)
    (R : List (Row × Fin b)), Groups f R ∧ RigidNames p f ∧ R.length = 5*b-3

theorem exact (b : Nat) (hb : 12 ≤ b) (he : b = 2*(b/2)) :
    Shortest (EnoughByAnswer (times b 10 (by decide) (by omega)) ⟨0,by decide⟩)
      (15*b+4) ↔ Has b := by
  letI : Radix b := ⟨hb,he⟩
  constructor
  · rintro ⟨_,w,hw,ok⟩
    obtain ⟨p,f,R,_,hg,hr,sz,_⟩ := Boundary.forced he (by omega) w ok (by omega)
    exact ⟨p,f,R,hg,hr,by omega⟩
  · rintro ⟨p,f,R,hg,hr,sz⟩
    obtain ⟨T,ht,hc⟩ := Boundary.profile he (by omega) hg hr (by omega)
    obtain ⟨P,D,h⟩ := assemble hg hr ht hc
    refine ⟨fun w ok => CarryBounds.lower10 b (by omega) w ok,into_word hg hr ?_ h⟩
    intro r
    have hm := List.mem_map_of_mem (size R) (ht.mem_iff.mpr (mem_digits _ r))
    change T.map (size R) = _ at hc
    rw [hc] at hm
    simp at hm
    omega

theorem specialization : Shortest Check.goal12 184 ↔ Has 12 :=
  exact 12 (by decide) rfl
#print axioms exact
#print axioms specialization
end EvenTen
