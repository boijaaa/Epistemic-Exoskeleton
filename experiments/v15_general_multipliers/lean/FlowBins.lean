import FlowPairs

/-! §2. Glue the connected bipartite multigraphs, one per group. -/

namespace Flow
open Multiplication

variable {V K : Type} [DecidableEq V] [DecidableEq K]

omit [DecidableEq K] in
theorem separate (L : List V) : ∃ W T, Stock W T ∧ L.Perm (W ++ T) := by
  induction L with
  | nil => exact ⟨[],[],⟨by simp,by simp⟩,.nil⟩
  | cons x L ih =>
    obtain ⟨W,T,h,p⟩ := ih
    by_cases hx : x ∈ W
    · refine ⟨W,x::T,⟨h.nd,?_⟩,(p.cons x).trans List.perm_middle.symm⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact hx
      · exact h.sub y ht
    · exact ⟨x::W,T,⟨List.nodup_cons.mpr ⟨hx,h.nd⟩,
        fun y hy => List.mem_cons_of_mem _ (h.sub _ hy)⟩,p.cons x⟩

def bin (f : V → K) (k : K) (L : List V) := L.filter (fun x => decide (f x = k))

omit [DecidableEq V] in
@[simp] theorem in_bin {f : V → K} {k : K} {L : List V} {x : V} :
    x ∈ bin f k L ↔ x ∈ L ∧ f x = k := by simp [bin]

omit [DecidableEq V] in
theorem bin_size (f : V → K) (k : K) (L : List V) :
    (bin f k L).length = (L.map f).count k := by
  rw [List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]
  exact congrArg List.length (List.filter_congr (by intro x _; apply Bool.eq_iff_iff.mpr; simp [Function.comp_def]))

omit [DecidableEq V] in
theorem by_bins (f : V → K) {D : List K} (nd : D.Nodup) {L : List V} (all : ∀ x ∈ L, f x ∈ D) :
    (D.bind (fun k => bin f k L)).Perm L := by
  induction D generalizing L with
  | nil =>
    have : L = [] := by
      cases L with
      | nil => rfl
      | cons x L => exact (List.not_mem_nil _ (all _ (List.mem_cons_self x L))).elim
    subst L; exact .nil
  | cons k D ih =>
    obtain ⟨abs,nu⟩ := List.nodup_cons.mp nd
    let p := fun v => decide (f v = k)
    let R := L.filter fun x => !(p x)
    have inR : ∀ x ∈ R, f x ∈ D := by
      intro x hx
      obtain ⟨h,h'⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (all x h) with e | t
      · simp [p,e] at h'
      · exact t
    have same : ∀ j ∈ D, bin f j R = bin f j L := by
      intro j hj
      unfold bin R
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases eq : f x = j
      · have ne : j ≠ k := fun e => abs (e ▸ hj)
        simp [p,eq,ne]
      · simp [eq]
    have eq : D.bind (fun j => bin f j R) = D.bind (fun j => bin f j L) :=
      congrArg List.join (List.map_congr_left same)
    have t := ih nu inR
    rw [eq] at t
    exact (t.append_left (bin f k L)).trans (List.filter_append_perm p L)

omit [DecidableEq V] [DecidableEq K] in
theorem by_parts {D : List K} {F H : K → List V} (p : ∀ k ∈ D, (F k).Perm (H k)) :
    (D.bind F).Perm (D.bind H) := by
  induction D with
  | nil => exact .nil
  | cons k D ih =>
    exact (p k (List.mem_cons_self _ _)).append (ih fun j hj => p j (List.mem_cons_of_mem _ hj))

omit [DecidableEq V] [DecidableEq K] in
theorem map_parts {A : Type} (D : List K) (F : K → List A) (f : A → V) :
    (D.bind F).map f = D.bind (fun k => (F k).map f) := by
  induction D with
  | nil => rfl
  | cons k D ih =>
    change (F k ++ D.bind F).map f = _ ++ _
    rw [List.map_append,ih]; rfl

omit [DecidableEq K] in
theorem small_group {U : List V} {x y : V} (hx : x ∈ U) (hy : y ∈ U)
    (h : U.length ≤ 1) : x = y := by
  by_cases e : x = y
  · exact e
  have h' := List.length_pos_of_mem ((List.mem_erase_of_ne e).mpr hx)
  rw [List.length_erase_of_mem hy] at h'
  omega

theorem glue {D : List K} {L S R : List V} {f g : V → K} (nd : D.Nodup)
    (ff : ∀ x, f x ∈ D) (gg : ∀ x, g x ∈ D) (one : L.Nodup) (full : ∀ x, x ∈ L)
    (degrees : ((L ++ S).map g).Perm (R.map f))
    (capacity : ∀ k, (bin f k L).length ≤ (bin g k S).length + 1)
    (covered : ∀ x, 2 ≤ (bin f (f x) L).length → x ∈ R) :
    ∃ E : List (V × V), (E.map Prod.fst).Perm (L ++ S) ∧
      (E.map Prod.snd).Perm R ∧ (∀ e ∈ E, g e.1 = f e.2) ∧
      ∀ c : V → Prop, (∀ x u v, (x,u) ∈ E → (x,v) ∈ E → (c u ↔ c v)) →
        ∀ u v, f u = f v → (c u ↔ c v) := by
  have part : ∀ k, ∃ E : List (V × V),
      (E.map Prod.fst).Perm (bin g k (L ++ S)) ∧
      (E.map Prod.snd).Perm (bin f k R) ∧ Tied E := by
    intro k
    obtain ⟨W,T,stock,perm⟩ := separate (bin f k R)
    have left : Stock (bin g k L) (bin g k S) :=
      ⟨one.sublist (List.filter_sublist _),fun x hx => in_bin.mpr ⟨full _,(in_bin.mp hx).2⟩⟩
    have bound : W.length ≤ (bin f k L).length := by
      apply length_le_of_subset _ _ stock.nd
      intro x hx
      have h := perm.symm.subset (List.mem_append_left T hx)
      exact in_bin.mpr ⟨full _,(in_bin.mp h).2⟩
    have sizes : (bin g k (L ++ S)).length = (W ++ T).length := by
      rw [← perm.length_eq,bin_size,bin_size,degrees.count_eq]
    have app : bin g k (L ++ S) = bin g k L ++ bin g k S := List.filter_append _ _
    rw [app,List.length_append,List.length_append] at sizes
    obtain ⟨E,a,b,c⟩ := bipartite left stock sizes (by have := capacity k; omega)
    rw [app]
    exact ⟨E,a,b.trans perm.symm,c⟩
  obtain ⟨E,m⟩ := Classical.axiomOfChoice part
  refine ⟨D.bind E,?_,?_,?_,?_⟩
  · rw [map_parts]
    exact (by_parts fun k _ => (m k).1).trans (by_bins _ nd (fun x _ => gg x))
  · rw [map_parts]
    exact (by_parts fun k _ => (m k).2.1).trans (by_bins _ nd (fun x _ => ff x))
  · intro e he
    obtain ⟨k,_,hk⟩ := List.mem_bind.mp he
    have a := (in_bin.mp ((m k).1.subset (List.mem_map_of_mem Prod.fst hk))).2
    have b := (in_bin.mp ((m k).2.1.subset (List.mem_map_of_mem Prod.snd hk))).2
    exact a.trans b.symm
  · intro c localEq u v uv
    by_cases large : 2 ≤ (bin f (f u) L).length
    · have V := covered v (by rw [← uv]; exact large)
      have snd := (m (f u)).2.1.symm
      exact (m (f u)).2.2 c
        (fun x i j hi hj => localEq x i j
          (List.mem_bind.mpr ⟨_,ff u,hi⟩) (List.mem_bind.mpr ⟨_,ff u,hj⟩))
        u (snd.subset (in_bin.mpr ⟨covered u large,rfl⟩))
        v (snd.subset (in_bin.mpr ⟨V,uv.symm⟩))
    · have e : u = v := small_group (U := bin f (f u) L)
        (in_bin.mpr ⟨full u,rfl⟩) (in_bin.mpr ⟨full v,uv.symm⟩) (by omega)
      rw [e]
end Flow
