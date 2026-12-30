import HallAssignment
import Flow
/-! 選んだ各枠の代表から、新しい数字配置における分割を組み立てる。 -/
namespace Coverage.Partition
open Multiplication
open scoped Classical
noncomputable section
variable {b m : Nat}

def classOf (P : Partition b m) (D : Fin b → Fin b) (x : Cell m b) :=
  P.f (x.1,D x.2)

private theorem select (P : Partition b m) (D : Fin b → Fin b) (F : Cell m b → Cell m b)
    (N : Fin m → Fin b → Fin m) (mat : matched P.R P.R (P.fits N D) F) :
    ∃ v : Cell m b → Cell m b, ∀ z ∈ P.R, P.classOf D (v z) = F z ∧ N (v z).1 (v z).2 = z.1 := by
  refine Classical.axiomOfChoice (r:=fun z v => z ∈ P.R → P.classOf D v = F z ∧ N v.1 v.2 = z.1) ?_
  intro z
  by_cases hz : z ∈ P.R
  · obtain ⟨i,hx,he⟩ := (mat.1 z hz).2
    exact ⟨((F z).1,i),fun _ => ⟨hx,he⟩⟩
  · exact ⟨z,fun h => False.elim (hz h)⟩

private theorem permute (P : Partition b m) (D : Fin b → Fin b) (F : Cell m b → Cell m b)
    (N : Fin m → Fin b → Fin m) (mat : matched P.R P.R (P.fits N D) F) :
    ∃ w : Cell m b → Cell m b, (∀ a ∈ P.R, P.classOf D (w a) = a) ∧
       ((P.R.map w).map Prod.fst).Perm ((P.R.map w).map (fun x => N x.1 x.2)) := by
  have fm : ∀ z ∈ P.R, F z ∈ P.R := fun z hz => (mat.1 z hz).1
  have onto := surjective_of_injective P.R P.groups.nodup F fm mat.2
  have choices : ∀ a, ∃ z, a ∈ P.R → z ∈ P.R ∧ F z = a := by
    intro a;by_cases h : a ∈ P.R
    · obtain ⟨z,hz,e⟩ := onto _ h; exact ⟨z,fun _ => ⟨hz,e⟩⟩
    · exact ⟨a,fun e => False.elim (h e)⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice choices
  obtain ⟨v,hv⟩ := P.select D F N mat
  let w := fun a => v (g a)
  have cw : ∀ a ∈ P.R, P.classOf D (w a) = a := fun a ha =>
    (hv _ (hg _ ha).1).1.trans (hg _ ha).2
  have perm : (P.R.map F).Perm P.R := by
    apply Recipe.perm_of_nodup (map_nd P.groups.nodup mat.2) P.groups.nodup
    intro a
    constructor
    · intro h;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact fm _ hz
    · intro h;exact List.mem_map.mpr (onto _ h)
  have eq : (P.R.map F).map w = P.R.map v := by
    rw [List.map_map]
    apply List.map_congr_left;intro z hz
    have h := hg _ (fm _ hz)
    exact congrArg v (mat.2 _ h.1 _ hz h.2)
  have eq1 : (P.R.map w).map Prod.fst = P.R.map Prod.fst := by
    rw [List.map_map]
    apply List.map_congr_left;intro a ha
    exact (P.groups.same ((w a).1,D (w a).2)).symm.trans (congrArg Prod.fst (cw _ ha))
  have eq2 : (P.R.map v).map (fun x => N x.1 x.2) = P.R.map Prod.fst := by
    rw [List.map_map]
    exact List.map_congr_left fun z hz => (hv _ hz).2
  have h := (perm.map w).map (fun x => N x.1 x.2)
  rw [eq,eq2] at h
  exact ⟨w,cw,by rw [eq1];exact h⟩

private theorem lift_name (P : Partition b m) {D : Fin b → Fin b} (hD : bij D)
    (w : Cell m b → Cell m b) : ∃ q, Flow.Names (fun x => w (P.classOf D x)) q := by
  obtain ⟨I,hi⟩ := Classical.axiomOfChoice hD.2
  refine ⟨I P.anchor,?_⟩
  intro σ h0 hd hq
  have h : ∀ r p q, P.f (r,p) = P.f (r,q) → σ (I p) r = σ (I q) r := by
    intro r p q he
    have e : P.classOf D (r,I p) = P.classOf D (r,I q) := by
      simp only [classOf,hi,he]
    exact (hq (r,I p)).trans (by simp only [];rw [e];exact (hq (r,I q)).symm)
  intro i r
  have z := P.rigid (fun p => σ (I p)) h0 (fun p => hd _) h (D i) r
  rw [hD.1 _ i (hi _)] at z;exact z

private theorem large (P : Partition b m) {D : Fin b → Fin b}
    (hm : 9≤m) (hb : 64*m*m≤b) (hG : m*b≤2*P.G+3*(m*m)) (w : Cell m b → Cell m b)
    (r : Fin m) : ∃ i, w (P.classOf D (r,i)) ≠ (r,i) := by
  apply Classical.byContradiction
  intro h
  have fixed : ∀ i, w (P.classOf D (r,i)) = (r,i) := fun i => Classical.byContradiction
    (fun he => h ⟨i,he⟩)
  have h1 : b ≤ P.degree r := by
    unfold degree;rw [← len_sub]
    apply Nat.le_trans (Nat.le_of_eq (digits_length b).symm)
    apply cards (f:=fun i => P.classOf D (r,i)) (digits_nodup _)
    · intro i _ j _ he
      exact congrArg Prod.snd ((fixed _).symm.trans ((congrArg w he).trans (fixed _)))
    · exact fun i _ => mem_sub.mpr ⟨P.groups.mem _,P.groups.same _⟩
  have h2 := P.degree_bound hm hG r
  have h3 := Nat.mul_le_mul_left (64*m) hm
  rw [Nat.mul_comm _ 9] at h3
  omega

theorem balanced (P : Partition b m) (hm : 9≤m) (hb : 64*m*m≤b) (hmb : m≤b)
    (hG : m*b≤2*P.G+3*(m*m)) :
    ∃ (f : Cell m b → Cell m b) (q : Fin b),
      (∀ x, (f x).1 = x.1) ∧ (∀ x, f (f x) = f x) ∧
      (∀ r : Fin m, ∃ i : Fin b, f (r,i) ≠ (r,i)) ∧ Flow.Names f q ∧
      (let R := (Recipe.scenes b m (by omega) hmb).filter (fun x => decide (f x = x))
       R.length=P.G ∧ (R.map Prod.fst).Perm
         (R.map (fun x => (times b m (by omega) hmb).next x.1 x.2))) := by
  obtain ⟨D,F,hD,mat⟩ := P.assign hm hb hmb hG
  obtain ⟨w,cw,perm⟩ := P.permute D F _ mat
  obtain ⟨q,names⟩ := P.lift_name hD w
  let f := fun x => w (P.classOf D x)
  have mem : ∀ x, P.classOf D x ∈ P.R := fun x => P.groups.mem _
  have aux : ∀ x : Cell m b, (P.classOf D x).1 = x.1 := fun x => P.groups.same _
  have fixed : ∀ a ∈ P.R, f (w a) = w a := fun a h => congrArg w (cw _ h)
  have same : ∀ x, (f x).1 = x.1 := by
    intro x
    exact (aux (f x)).symm.trans ((congrArg Prod.fst (cw _ (mem x))).trans (aux x))
  refine ⟨f,q,same,fun x => fixed _ (mem x),P.large hm hb hG w,names,?_⟩
  let L := (Recipe.scenes b m (by omega) hmb).filter (fun x => decide (f x = x))
  have nd : (P.R.map w).Nodup :=
    map_nd P.groups.nodup fun a ha b hb e =>
      (cw a ha).symm.trans ((congrArg (P.classOf D) e).trans (cw b hb))
  have h : L.Perm (P.R.map w) := by
    apply Recipe.perm_of_nodup _ nd
    · intro x
      constructor
      · intro hx
        have he : f x = x := of_decide_eq_true (List.mem_filter.mp hx).2
        exact List.mem_map.mpr ⟨_,mem x,he⟩
      · intro hx
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        exact List.mem_filter.mpr ⟨Recipe.scenes_all _ _ _ _ _,decide_eq_true (fixed a ha)⟩
    · exact (Recipe.scenes_nodup _ _ _ _).sublist (List.filter_sublist _)
  exact ⟨h.length_eq.trans (List.length_map ..), (h.map _).trans (perm.trans (h.symm.map _))⟩

#print axioms balanced
end
end Coverage.Partition
