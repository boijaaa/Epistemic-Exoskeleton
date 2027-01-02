import Cost
namespace Boundary
open Multiplication BoundaryBridge
variable {α Q V A : Type} [Ring2 A]

theorem choose_sum (w : V → A) (vs : List V) (z : A) (hn : z * P vs w ≠ 0) :
    ∃ v ∈ vs, z * w v ≠ 0 := by
  apply Classical.byContradiction; intro h
  apply hn; unfold P; rw [←sum_mul_left]; apply sum_eq_zero
  intro v hv; exact Classical.byContradiction (fun hn => h ⟨v,hv,hn⟩)

variable [DecidableEq Q] [DecidableEq V]
def occ (L : List α) (d : α → List Q) (p : Q) :=
  (L.filter fun x => decide (p ∈ d x)).length

omit [DecidableEq V] in
theorem saturation (θ : Q → V → A) (c : α → List V) (d : α → List Q)
    (p : Q) (vs : List V) (L : List α) (hsub : ∀ x ∈ L, ∀ v ∈ c x, v ∈ vs)
    (z : A) (hn : z * prod (L.map (valAt θ c d)) ≠ 0) :
    ∃ T : List V, T.length = occ L d p ∧ (∀ v ∈ T, v ∈ vs) ∧ z * prod (T.map (θ p)) ≠ 0 := by
  induction L generalizing z with
  | nil => exact ⟨[],rfl,by simp,hn⟩
  | cons x L ih =>
    simp only [List.map_cons,prod,←Ring2.mul_assoc] at hn
    rw [Ring2.mul_assoc,Ring2.mul_comm (valAt θ c d x),←Ring2.mul_assoc] at hn
    obtain ⟨v,hv,h⟩ := choose_sum (block θ (d x)) (c x) _ hn
    rw [Ring2.mul_assoc,Ring2.mul_comm _ (block _ _ _),←Ring2.mul_assoc] at h
    obtain ⟨T,ht,hs,hn'⟩ := ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) _ h
    simp only [occ,List.filter_cons] at ht ⊢
    by_cases hpx : p ∈ d x
    · refine ⟨v::T,by simp [hpx,ht],?_,?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with rfl|h'
        · exact hsub x (List.mem_cons_self _ _) _ hv
        · exact hs a h'
      · obtain ⟨e,he⟩ := prod_mem (fun i => θ i v) _ p hpx
        intro hh; apply hn'; unfold block; rw [he]
        simp only [List.map_cons,prod] at hh
        rw [show z * (θ p v * e) * prod (T.map (θ p)) = z * (θ p v * prod (T.map (θ p))) * e by ac_rfl,
            hh,zero_mul]
    · refine ⟨T,by simp [hpx,ht],hs,?_⟩
      intro hh; apply hn'
      rw [Ring2.mul_assoc,Ring2.mul_comm (block _ _ _),←Ring2.mul_assoc,hh,zero_mul]

def shift (θ : Q → V → A) (p : Q) (u : A) (i : Q) (v : V) :=
  if i = p then θ i v + u else θ i v

omit [DecidableEq V] in
theorem change_at (θ : Q → V → A) (p : Q) (u : A) (vs : List V)
    (D : List Q) (hd : D.Nodup) :
    P vs (block (shift θ p u) D) = P vs (block θ D) +
      u * (if p ∈ D then P vs (block θ (D.erase p)) else 0) := by
  have he : ∀ L : List Q, p ∉ L → ∀ v, block (shift θ p u) L v = block θ L v := by
    intro L h v; unfold block; congr 1; apply List.map_congr_left
    intro i hi; exact if_neg fun (h' : i = p) => h (h' ▸ hi)
  by_cases h : p ∈ D
  · rw [if_pos h]; unfold P; rw [←sum_mul_left,←sum_add]
    congr 1; apply List.map_congr_left; intro v _
    have e : ∀ τ : Q → V → A, block τ D v = τ p v * block τ (D.erase p) v :=
      fun τ => prod_perm ((List.perm_cons_erase h).map (fun i => τ i v))
    rw [e,e θ,he _ (fun h => ((hd.mem_erase_iff.mp h).1) rfl)]
    simp [shift,add_mul]
  · rw [if_neg h,mul_zero,add_zero,funext (he D h)]

theorem change_prod (w w' t : α → A) (u : A) (hu : u*u = 0) (L : List α)
    (hw : ∀ x ∈ L, w' x = w x + u * t x) :
    u * prod (L.map w') = u * prod (L.map w) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have h := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,prod,hw x (List.mem_cons_self _ _),←Ring2.mul_assoc,Ring2.mul_add,hu,zero_mul,add_zero]
    rw [Ring2.mul_comm u, Ring2.mul_assoc, Ring2.mul_assoc,h]

variable [DecidableEq α]
def replace (w : α → A) (a : α) (v : A) (x : α) := if x = a then v else w x

theorem one_change (w w' t : α → A) (u : A) (hu : u*u = 0) (L : List α) (hl : L.Nodup)
    (hw : ∀ x ∈ L, w' x = w x + u * t x) (z : A)
    (h : z * prod (L.map w') ≠ z * prod (L.map w)) :
    ∃ a ∈ L, z * prod (L.map (replace w a (t a))) ≠ 0 := by
  induction L generalizing z with
  | nil => exact (h rfl).elim
  | cons x L ih =>
    have ht := fun y hy => hw y (List.mem_cons_of_mem x (l:=L) hy)
    by_cases hh : z*w x * prod (L.map w') = z*w x * prod (L.map w)
    · refine ⟨x,List.mem_cons_self _ _,?_⟩
      have e : L.map (replace w x (t x)) = L.map w := by
        apply List.map_congr_left; intro y hy
        exact if_neg fun (hyx : y = x) => (List.nodup_cons.mp hl).1 (hyx ▸ hy)
      intro hz; apply h
      rw [List.map_cons,prod,e,show replace w x (t x) x = t x by exact if_pos rfl] at hz
      rw [List.map_cons,prod,hw _ (List.mem_cons_self _ _),add_mul,Ring2.mul_add,←Ring2.mul_assoc,hh,
        List.map_cons,prod,←Ring2.mul_assoc z (w x)]
      have he : z * (u * t x * prod (L.map w')) = 0 := by
        rw [show z * (u * t x * prod (L.map w')) = z * (t x * (u * prod (L.map w'))) by ac_rfl,
          change_prod w w' t u hu L ht,
          show z * (t x * (u * prod (L.map w))) = z * (t x * prod (L.map w)) * u by ac_rfl,hz,zero_mul]
      rw [he,add_zero]
    · obtain ⟨a,ha,he⟩ := ih (List.nodup_cons.mp hl).2 ht _ hh
      refine ⟨a,List.mem_cons_of_mem _ ha,?_⟩
      have hxa : x ≠ a := fun h => (List.nodup_cons.mp hl).1 (h.symm ▸ ha)
      rw [List.map_cons,prod,show replace w a (t a) x = w x by exact if_neg hxa,←Ring2.mul_assoc]
      exact he

theorem reduce (θ : Q → V → A) (hs : ∀ p v, θ p v * θ p v = 0)
    (c : α → List V) (d : α → List Q) (p : Q) (vs : List V) (hvs : 0 < vs.length)
    (L : List α) (hl : L.Nodup) (hd : ∀ x ∈ L, (d x).Nodup)
    (hsub : ∀ x ∈ L, ∀ v ∈ c x, v ∈ vs) (ho : vs.length ≤ occ L d p)
    (hn : prod (L.map (valAt θ c d)) ≠ 0) :
    ∃ a ∈ L, p ∈ d a ∧ prod (L.map (valAt θ c (fun x => if x = a then (d x).erase p else d x))) ≠ 0 := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_length_pos hvs
  let u := θ p v
  let τ := shift θ p u
  have hu : u*u = 0 := hs p v
  have hz : prod (L.map (valAt τ c d)) = 0 := by
    apply Classical.byContradiction; intro h
    obtain ⟨T,he,ht,hz⟩ := saturation τ c d p vs L hsub 1 (by rw [one_mul];exact h)
    rw [one_mul] at hz
    have hsq : ∀ w ∈ T, τ p w * τ p w = 0 := by
      intro w _
      simp only [τ,shift,if_true,Ring2.mul_add,add_mul,hs,hu,zero_add,add_zero]
      rw [Ring2.mul_comm,add_self]
    have hle := length_le_of_subset T (vs.erase v) (distinct _ _ hsq hz) (by
      intro w hw
      have hne : w ≠ v := by
        intro h;subst w; apply hz; exact prod_eq_zero _ _ _ hw (by simp [τ,shift,u,add_self])
      exact (List.mem_erase_of_ne hne).mpr (ht _ hw))
    rw [List.length_erase_of_mem hv] at hle; omega
  let t := fun x => if p ∈ d x then P (c x) (block θ ((d x).erase p)) else (0 : A)
  obtain ⟨a,ha,hh⟩ := one_change (valAt θ c d) (valAt τ c d) t u hu L hl
    (fun x hx => change_at θ p u (c x) (d x) (hd x hx)) 1 (by rw [one_mul,one_mul,hz];exact Ne.symm hn)
  rw [one_mul] at hh
  have hpa : p ∈ d a := by
    apply Classical.byContradiction;intro h; apply hh
    exact prod_eq_zero _ _ _ ha (by simp [replace,t,h])
  refine ⟨a,ha,hpa,?_⟩
  have e : replace (valAt θ c d) a (t a) =
      valAt θ c (fun x => if x = a then (d x).erase p else d x) := by
    funext x; by_cases h : x = a
    · subst x; simp [replace,t,hpa,valAt]
    · simp [replace,h,valAt]
  rwa [e] at hh

theorem delete_many (θ : Q → V → A) (hs : ∀ p v, θ p v * θ p v = 0)
    (c : α → List V) (d : α → List Q) (vs : List V) (hvs : 0 < vs.length)
    (L : List α) (hl : L.Nodup) (hd : ∀ x ∈ L, (d x).Nodup)
    (hsub : ∀ x ∈ L, ∀ v ∈ c x, v ∈ vs) (U : List Q) (hu : U.Nodup)
    (ho : ∀ p ∈ U, vs.length ≤ occ L d p)
    (hn : prod (L.map (valAt θ c d)) ≠ 0) :
    ∃ d' : α → List Q, prod (L.map (valAt θ c d')) ≠ 0 ∧
      mass L d' + U.length = mass L d ∧
      ∀ x ∈ L, ((d x).filter fun p => decide (p ∉ U)).length ≤ (d' x).length := by
  induction U generalizing d with
  | nil => exact ⟨d,hn,rfl,by intro x _; exact List.length_filter_le _ _⟩
  | cons p U ih =>
    obtain ⟨a,ha,hp,h⟩ := reduce θ hs c d p vs hvs L hl hd hsub (ho p (List.mem_cons_self _ _)) hn
    let e := fun x => if x = a then (d x).erase p else d x
    have hd' : ∀ x ∈ L, (e x).Nodup := by
      intro x hx; unfold e; split
      · exact (hd x hx).erase _
      · exact hd x hx
    have he : ∀ q, q ≠ p → ∀ x, q ∈ e x ↔ q ∈ d x := by
      intro q hq x; unfold e; split
      · exact List.mem_erase_of_ne hq
      · rfl
    have ho' : ∀ q ∈ U, vs.length ≤ occ L e q := by
      intro q hq
      have hnq : q ≠ p := fun eq => (List.nodup_cons.mp hu).1 (eq ▸ hq)
      have eq : occ L e q = occ L d q := by
        unfold occ; congr 1; apply List.filter_congr
        intro x _; exact decide_eq_decide.mpr (he q hnq x)
      rw [eq]; exact ho q (List.mem_cons_of_mem _ hq)
    obtain ⟨d',hn',hm,hk⟩ := ih e hd' (List.nodup_cons.mp hu).2 ho' h
    refine ⟨d',hn',?_,?_⟩
    · have aux : (L.erase a).bind e = (L.erase a).bind d := by
        unfold List.bind
        rw [List.map_congr_left (l:=L.erase a) (f:=e) (g:=d)
          (fun x hx => if_neg (hl.mem_erase_iff.mp hx).1)]
      have heq : mass L e + 1 = mass L d := by
        unfold mass
        rw [((List.perm_cons_erase ha).bind_right e).length_eq,
          ((List.perm_cons_erase ha).bind_right d).length_eq,List.bind_cons,List.bind_cons,aux,
          List.length_append,List.length_append,show e a = (d a).erase p by exact if_pos rfl,
          List.length_erase_of_mem hp]
        have := List.length_pos_of_mem hp; omega
      rw [List.length_cons]; omega
    · intro x hx
      apply Nat.le_trans _ (hk x hx)
      apply length_le_of_subset _ _ ((hd x hx).sublist (List.filter_sublist _))
      intro q hq
      obtain ⟨hq,hu'⟩ := List.mem_filter.mp hq
      have nh := of_decide_eq_true hu'
      exact List.mem_filter.mpr ⟨(he q (fun eq => nh (List.mem_cons.mpr (.inl eq))) x).mpr hq,
        decide_eq_true (fun h => nh (List.mem_cons_of_mem _ h))⟩
end Boundary
