import BoundaryPins

/-! Choosing pinned groups and one or two removable positions at bases 41,42.
    The only additional input to pins20 is the sharper bound of three pure rows. -/
namespace BoundaryBridge
open Multiplication
variable {b m : Nat} {p0 : Fin b} {f : Fin m × Fin b → Fin m × Fin b}
    {R : List (Fin m × Fin b)} {S : List (Fin m)}

namespace Twenty

def keep (U L : List (Fin b)) := L.filter fun p => decide (p ∉ U)

theorem cover (U L : List (Fin b)) (hn : L.Nodup) :
    L.length ≤ U.length + (keep U L).length := by
  rw [← List.length_append]
  apply length_le_of_subset _ _ hn
  intro x hx
  rw [List.mem_append]
  by_cases h : x ∈ U
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)

theorem join_bound {A B : Type} (g : A → List B) (n : Nat) (L : List A)
    (h : ∀ a ∈ L, (g a).length ≤ n) : (L.bind g).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (List.mem_cons_self _ _)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.bind_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem mem_row {r : Fin m} {ρ : Fin m × Fin b} :
    ρ ∈ restricted R [r] ↔ ρ ∈ R ∧ ρ.1 = r := by simp [restricted]

theorem nd (f : Fin m × Fin b → Fin m × Fin b) (ρ : Fin m × Fin b) :
    (cells f ρ).Nodup := (digits_nodup b).sublist (List.filter_sublist _)

theorem row_bound (hg : Groups f R) (r : Fin m) (U : List (Fin b)) (n : Nat)
    (h : ∀ ρ ∈ R, ρ.1 = r → (keep U (cells f ρ)).length ≤ n) :
    b ≤ U.length + (restricted R [r]).length*n := by
  let g := fun ρ => keep U (cells f ρ)
  have h1 := join_bound g n (restricted R [r]) (by
    intro ρ hρ
    obtain ⟨hρ',he⟩ := mem_row.mp hρ
    exact h ρ hρ' he)
  have h2 : (digits b).length ≤ (U ++ (restricted R [r]).bind g).length := by
    apply length_le_of_subset _ _ (digits_nodup b)
    intro p hp
    rw [List.mem_append]
    by_cases h : p ∈ U
    · exact Or.inl h
    · refine Or.inr (List.mem_bind.mpr ⟨f (r,p),mem_row.mpr ⟨hg.mem _,hg.same _⟩,?_⟩)
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp,decide_eq_true ?_⟩,decide_eq_true h⟩
      rw [hg.same]
  rw [digits_length,List.length_append] at h2
  omega

theorem add_row (r : Fin m) (hr : r ∉ S) (R : List (Fin m × Fin b)) :
    (restricted R (r :: S)).length = (restricted R [r]).length + (restricted R S).length := by
  unfold restricted
  induction R with
  | nil => rfl
  | cons ρ R ih =>
    by_cases he : ρ.1 = r
    · simp [List.filter_cons,he,hr] at ih ⊢
      omega
    · by_cases h : ρ.1 ∈ S
      · simp [List.filter_cons,he,h] at ih ⊢
        omega
      · simpa [List.filter_cons,he,h] using ih

theorem many_rows (hs : S.Nodup) (n : Nat) (h : ∀ r ∈ S, n ≤ (restricted R [r]).length) :
    S.length*n ≤ (restricted R S).length := by
  induction S with
  | nil => simp
  | cons r S ih =>
    obtain ⟨hr,hn⟩ := List.nodup_cons.mp hs
    have h1 := h r (List.mem_cons_self _ _)
    have h2 := ih hn (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [add_row r hr, List.length_cons, Nat.succ_mul]
    omega

def Dense (R : List (Fin m × Fin b)) (r : Fin m) := b-21 ≤ (restricted R [r]).length

theorem few_dense (hb : b = 41 ∨ b = 42) (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) (hd : ∀ r ∈ S, Dense R r) :
    S.length ≤ (if b = 41 then 15 else 7) := by
  let n := if b = 41 then 16 else 8
  let T := S.take n
  have hsub : T.Sublist S := List.take_sublist n S
  have hn := hs.sublist hsub
  have hlow := many_rows (R := R) hn (b-21) (fun _ h => hd _ (hsub.subset h))
  have lT : T.length = min n S.length := List.length_take _ _
  apply Classical.byContradiction
  intro h
  rcases hb with h41|h42
  · simp [n,h41] at h lT
    have l : T.length = 16 := by omega
    have hu := parity_subset hg hR hn (k:=8) l 3 (by omega)
    rw [l] at hlow
    omega
  · simp [n,h42] at h lT
    have l : T.length = 8 := by omega
    have hu := C8 (by omega) hg hR hn l
    rw [l] at hlow
    omega

theorem pure_dense (hb : b = 41 ∨ b = 42) (hg : Groups f R) {r : Fin m}
    (h : Pure f R r) : Dense R r := by
  have hh := capacity hg (S:=[r]) (by simp) 2 (by
    intro ρ hρ
    obtain ⟨hr,he⟩ := mem_row.mp hρ
    exact h ρ hr he)
  rw [show [r].length = 1 by rfl] at hh
  unfold Dense
  omega

theorem surviving_pair (hb : b = 41 ∨ b = 42) (hg : Groups f R) (hR : RigidNames p0 f)
    {r r0 : Fin m} (hr : r ≠ r0) (hp : Pure f R r0) {U : List (Fin b)}
    (hu : U.length ≤ 2) : ∃ ρ ∈ R, ρ.1 = r ∧ 2 ≤ (keep U (cells f ρ)).length := by
  apply Classical.byContradiction
  intro h
  have h1 := row_bound hg r U 1 (by
    intro ρ hρ he
    have hn : ¬ 2 ≤ (keep U (cells f ρ)).length := fun hx => h ⟨ρ,hρ,he,hx⟩
    omega)
  have h2 := C2 hg hR (S:=[r,r0]) (by simp [hr]) rfl
  rw [add_row r (by simp [hr])] at h2
  have h3 := pure_dense hb hg hp
  unfold Dense at h3
  omega

def Failure (f : Fin m × Fin b → Fin m × Fin b) (R : List (Fin m × Fin b))
    (r : Fin m) (U : List (Fin b)) : Prop :=
  ∀ ρ ∈ R, ρ.1 = r → (keep U (cells f ρ)).length ≤ 2

theorem big {r : Fin m} {U : List (Fin b)} (h : ¬ Failure f R r U) :
    ∃ ρ ∈ R, ρ.1 = r ∧ 3 ≤ (keep U (cells f ρ)).length := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro ρ hm he
  have h1 : ¬ 3 ≤ (keep U (cells f ρ)).length := fun ht => hn ⟨ρ,hm,he,ht⟩
  omega

theorem keep_nil (L : List (Fin b)) : keep [] L = L := by
  apply List.filter_eq_self.mpr
  intro p _
  exact decide_eq_true (List.not_mem_nil _)

theorem full {r : Fin m} (h : ¬ Pure f R r) :
    ∃ ρ ∈ R, ρ.1 = r ∧ 3 ≤ (cells f ρ).length := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro ρ hm he
  have h1 : ¬ 3 ≤ (cells f ρ).length := fun ht => hn ⟨ρ,hm,he,ht⟩
  omega

theorem hit1 {x : Fin b} {A : List (Fin b)} (h : 3 ≤ A.length)
    (h1 : (keep [x] A).length ≤ 2) : x ∈ A := by
  apply Classical.byContradiction
  intro hn
  have he : keep [x] A = A := by
    apply List.filter_eq_self.mpr
    intro p hp
    exact decide_eq_true (by simp; intro he; exact hn (he ▸ hp))
  rw [he] at h1
  omega

theorem hit2 {x y : Fin b} {A : List (Fin b)} (h : 3 ≤ A.length)
    (h2 : (keep [x,y] A).length ≤ 2) : x ∈ A ∨ y ∈ A := by
  apply Classical.byContradiction
  intro hn
  have he : keep [x,y] A = A := by
    apply List.filter_eq_self.mpr
    intro p hp
    apply decide_eq_true
    intro hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hn (Or.inl hp)
    · exact hn (Or.inr hp)
  rw [he] at h2
  omega

theorem hit4 {x y : Fin b} {A : List (Fin b)} (hn : A.Nodup) (h : 4 ≤ A.length)
    (h2 : (keep [x,y] A).length ≤ 2) : A.length = 4 ∧ x ∈ A ∧ y ∈ A := by
  have h0 := cover [x,y] A hn
  rw [show [x,y].length = 2 by rfl] at h0
  refine ⟨by omega,?_,?_⟩
  · apply Classical.byContradiction
    intro hx
    have he : keep [x,y] A = keep [y] A := by
      apply List.filter_congr
      intro z hz
      have hzx : z ≠ x := fun e => hx (e ▸ hz)
      simp [hzx]
    have hv := cover [y] A hn
    rw [show [y].length = 1 by rfl, ← he] at hv
    omega
  · apply Classical.byContradiction
    intro hy
    have he : keep [x,y] A = keep [x] A := by
      apply List.filter_congr
      intro z hz
      have hzy : z ≠ y := fun e => hy (e ▸ hz)
      simp [hzy]
    have hv := cover [x] A hn
    rw [show [x].length = 1 by rfl, ← he] at hv
    omega

def Hazards (f : Fin m × Fin b → Fin m × Fin b) (R : List (Fin m × Fin b))
    (r : Fin m) (A : List (Fin b)) (B : List (Fin b × Fin b)) : Prop :=
  A.length ≤ (if b-21 ≤ (restricted R [r]).length then 3 else 0) ∧ B.length ≤ 18 ∧
  (∀ x, Failure f R r [x] → x ∈ A) ∧
  (∀ x y, Failure f R r [x,y] → x ∈ A ∨ y ∈ A ∨ (x,y) ∈ B)

theorem big_hazards {r : Fin m} {ρ : Fin m × Fin b}
    (hr : ρ ∈ R) (he : ρ.1 = r) (hn : 4 ≤ (cells f ρ).length) :
    ∃ A B, Hazards f R r A B := by
  let T := cells f ρ
  refine ⟨[],if T.length = 4 then product T T else [],?_,?_,?_,?_⟩
  · simp
  · split
    · next ht => rw [product_length,ht]; decide
    · simp
  · intro x hx
    have h1 := hx ρ hr he
    have h2 := cover [x] _ (nd f ρ)
    rw [show [x].length = 1 by rfl] at h2
    omega
  · intro x y h
    obtain ⟨ht,hx,hy⟩ := hit4 (nd f ρ) hn (h ρ hr he)
    refine Or.inr (Or.inr ?_)
    rw [if_pos (show T.length = 4 from ht)]
    exact mem_product.mpr ⟨hx,hy⟩

/-- Each non-pure row either has one exceptional triple, or forbids at
    most 18 ordered pairs. Only rows with many groups can have a single
    exceptional triple. -/
theorem hazards (hg : Groups f R) (hb : b = 41 ∨ b = 42)
    {r : Fin m} (hp : ¬ Pure f R r) : ∃ A B, Hazards f R r A B := by
  obtain ⟨ρ,hr,he,hl⟩ := full hp
  by_cases h4 : 4 ≤ (cells f ρ).length
  · exact big_hazards hr he h4

  have ha : (cells f ρ).length = 3 := by omega
  by_cases hd : b-21 ≤ (restricted R [r]).length
  · refine ⟨cells f ρ, [], by rw [if_pos hd,ha]; decide, by simp, ?_, ?_⟩
    · intro x hx
      exact hit1 hl (hx _ hr he)
    · intro x y h
      exact (hit2 hl (h _ hr he)).elim Or.inl (fun z => Or.inr (Or.inl z))
  · obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos (show 0 < (cells f ρ).length by omega)
    have survives : ¬ Failure f R r [z] := by
      intro hh
      have h := row_bound hg r [z] 2 hh
      rw [show [z].length = 1 by rfl] at h
      omega
    obtain ⟨τ,ht,et,kt⟩ := big survives
    have hdiff : ρ ≠ τ := by
      intro h
      subst τ
      have eq : keep [z] (cells f ρ) = (cells f ρ).erase z := by
        rw [(nd f ρ).erase_eq_filter]
        apply List.filter_congr
        intro p _
        apply Bool.eq_iff_iff.mpr
        simp
      rw [eq,List.length_erase_of_mem hz] at kt
      omega
    have hle : (keep [z] (cells f τ)).length ≤ (cells f τ).length :=
      List.length_filter_le _ _
    by_cases ht4 : 4 ≤ (cells f τ).length
    · exact big_hazards ht et ht4
    have ha' : (cells f τ).length = 3 := by omega
    have disj : ∀ i, i ∈ cells f ρ → i ∈ cells f τ → False := by
      intro i hi hj
      have ei := of_decide_eq_true (List.mem_filter.mp hi).2
      have ej := of_decide_eq_true (List.mem_filter.mp hj).2
      rw [he] at ei
      rw [et] at ej
      exact hdiff (ei.symm.trans ej)
    refine ⟨[], product (cells f ρ) (cells f τ) ++ product (cells f τ) (cells f ρ),
      by simp, ?_, ?_, ?_⟩
    · rw [List.length_append,product_length,product_length,ha,ha']; decide
    · intro x h
      exact (disj x (hit1 hl (h _ hr he)) (hit1 (by omega) (h _ ht et))).elim
    · intro x y h
      refine Or.inr (Or.inr (List.mem_append.mpr ?_))
      rcases hit2 hl (h _ hr he) with hx|hy <;>
        rcases hit2 (by omega) (h _ ht et) with hx'|hy'
      · exact (disj x hx hx').elim
      · exact Or.inl (mem_product.mpr ⟨hx,hy'⟩)
      · exact Or.inr (mem_product.mpr ⟨hx',hy⟩)
      · exact (disj y hy hy').elim


/-- Pick an ordered pair of distinct positions. The diagonal is discarded
    by adding at most b exceptional pairs. -/
theorem ordered_pair {V : List (Fin b)} {B : List (Fin b × Fin b)}
    (hv : V.Nodup) (hlen : 27 ≤ V.length) (hb : b ≤ 42) (hB : B.length ≤ 38*18) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ (x,y) ∉ B := by
  apply Classical.byContradiction
  intro h
  let D := (digits b).map fun z => (z,z)
  have hd : D.length = b := by unfold D; rw [List.length_map,digits_length]
  have bad : (product V V).length ≤ (B ++ D).length := by
    apply length_le_of_subset _ _ (product_nodup hv hv)
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    rw [List.mem_append]
    by_cases eq : x = y
    · subst y
      exact Or.inr (List.mem_map.mpr ⟨x,mem_digits _ _,rfl⟩)
    · by_cases hm : (x,y) ∈ B
      · exact Or.inl hm
      · exact (h ⟨x,hx,y,hy,eq,hm⟩).elim
  rw [product_length,List.length_append,hd] at bad
  have := Nat.mul_le_mul hlen hlen
  omega

/-- When at least two rows are pure, delete one digit at base 41 or
    two at base 42 while retaining a triple in every non-pure row. -/
theorem remove_positions (hb : b = 41 ∨ b = 42) (hg : Groups f R) (hR : RigidNames p0 f)
    {T N : List (Fin m)} (ht : T.Nodup) (hn : N.Nodup) (ht2 : 2 ≤ T.length)
    (hn38 : N.length ≤ 38) (hT : ∀ r ∈ T, Pure f R r) (hN : ∀ r ∈ N, ¬Pure f R r) :
    ∃ U : List (Fin b), U.Nodup ∧ U.length = b-40 ∧ ∀ r ∈ N, ¬ Failure f R r U := by
  let D := N.filter fun r => decide (b-21 ≤ (restricted R [r]).length)
  have hsub : D.Sublist N := List.filter_sublist _
  have hd : D.Nodup := hn.sublist hsub
  have hcomb : (T ++ D).Nodup := by
    refine List.pairwise_append.mpr ⟨ht,hd,?_⟩
    intro a ha a' ha' he
    subst a'
    exact hN a (hsub.subset ha') (hT a ha)
  have hlim := few_dense hb hg hR hcomb (by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact pure_dense hb hg (hT _ h)
    · unfold Dense; exact of_decide_eq_true (List.mem_filter.mp h).2)
  rw [List.length_append] at hlim
  have hall : ∀ r : Fin m, ∃ P : List (Fin b) × List (Fin b × Fin b),
      r ∈ N → Hazards f R r P.1 P.2 := by
    intro r
    by_cases hr : r ∈ N
    · obtain ⟨A,B,hh⟩ := hazards hg hb (hN _ hr)
      exact ⟨(A,B),fun _ => hh⟩
    · exact ⟨([],[]),fun h => (hr h).elim⟩
  obtain ⟨P,hP⟩ := Classical.axiomOfChoice hall
  let A := D.bind fun r => (P r).1
  let B := N.bind fun r => (P r).2
  have hA : A.length ≤ D.length*3 := by
    apply join_bound
    intro r hr
    have hv := (hP r (hsub.subset hr)).1
    rw [if_pos (of_decide_eq_true (List.mem_filter.mp hr).2)] at hv
    exact hv
  have hB : B.length ≤ N.length*18 := by
    apply join_bound
    intro r hr
    exact (hP _ hr).2.1
  have inA : ∀ r ∈ N, ∀ x ∈ (P r).1, x ∈ A := by
    intro r hr x hx
    have hv := (hP r hr).1
    have hdense : b-21 ≤ (restricted R [r]).length := by
      by_cases h : b-21 ≤ (restricted R [r]).length
      · exact h
      · rw [if_neg h] at hv
        rw [List.length_eq_zero.mp (show (P r).1.length = 0 by omega)] at hx
        exact (List.not_mem_nil _ hx).elim
    exact List.mem_bind.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true hdense⟩,hx⟩
  let V := keep A (digits b)
  have hv : V.Nodup := (digits_nodup b).sublist (List.filter_sublist _)
  have hvlen : b ≤ A.length + V.length := by
    have hc := cover A _ (digits_nodup b)
    rw [digits_length] at hc
    exact hc
  have havoid : ∀ x ∈ V, x ∉ A :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  rcases hb with hb | hb
  · rw [if_pos hb] at hlim
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (show 0 < V.length by omega)
    refine ⟨[x],by simp, by rw [show [x].length = 1 by rfl]; omega, ?_⟩
    intro r hr hbad
    exact havoid x hx (inA r hr x ((hP _ hr).2.2.1 x hbad))
  · rw [if_neg (by omega : ¬ b = 41)] at hlim
    obtain ⟨x,hx,y,hy,hnxy,hxy⟩ := ordered_pair hv (by omega) (by omega)
      (B := B) (by omega)
    refine ⟨[x,y],by simp [hnxy], by rw [show [x,y].length = 2 by rfl]; omega, ?_⟩
    intro r hr hbad
    rcases (hP _ hr).2.2.2 x y hbad with hx' | hy' | hxy'
    · exact havoid x hx (inA r hr x hx')
    · exact havoid y hy (inA r hr y hy')
    · exact hxy (List.mem_bind.mpr ⟨r,hr,hxy'⟩)


def PinGoal (f : Fin m × Fin b → Fin m × Fin b) (R : List (Fin m × Fin b))
    (S : List (Fin m)) (pin : Fin m × Fin b → Bool) (r0 : Fin m) (U : List (Fin b)) : Prop :=
  (∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true) ∧ U.Nodup ∧
  (∀ ρ ∈ restricted R S, pin ρ = true → 2 ≤ (keep U (cells f ρ)).length) ∧
  (((restricted R S).filter fun ρ => pin ρ && decide ((keep U (cells f ρ)).length = 2))).length
    ≤ U.length + (42-b)

/-- Pin one representative at every required row. A pinned block of
    remaining size two must belong to the designated list T. -/
theorem select (p0 : Fin b) (hg : Groups f R) {U : List (Fin b)} (hu : U.Nodup)
    {r0 : Fin m} {T : List (Fin m)} (ht : T.Nodup)
    (limit : (T.erase r0).length ≤ U.length + (42-b))
    (h : ∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ 2 ≤ (keep U (cells f ρ)).length ∧
      ((keep U (cells f ρ)).length = 2 → r ∈ T)) :
    ∃ pin, PinGoal f R S pin r0 U := by
  have sel : ∀ r : Fin m, ∃ ρ : Fin m × Fin b, r ∈ S → r ≠ r0 →
      ρ ∈ R ∧ ρ.1 = r ∧ 2 ≤ (keep U (cells f ρ)).length ∧
      ((keep U (cells f ρ)).length = 2 → r ∈ T) := by
    intro r
    by_cases hr : r ∈ S ∧ r ≠ r0
    · obtain ⟨ρ,hρ⟩ := h r hr.1 hr.2
      exact ⟨ρ,fun _ _ => hρ⟩
    · exact ⟨(r,p0),fun hx hy => (hr ⟨hx,hy⟩).elim⟩
  obtain ⟨pick,hpick⟩ := Classical.axiomOfChoice sel
  let pin := fun ρ : Fin m × Fin b => decide (ρ.1 ≠ r0 ∧ pick ρ.1 = ρ)
  have pin_spec : ∀ ρ, pin ρ = true → ρ.1 ≠ r0 ∧ pick ρ.1 = ρ :=
    fun _ h => of_decide_eq_true h
  refine ⟨pin,?_,hu,?_,?_⟩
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
  · let F := (restricted R S).filter fun ρ => pin ρ && decide ((keep U (cells f ρ)).length = 2)
    have hF : F.Nodup :=
      (hg.nodup.sublist (show (restricted R S).Sublist R from List.filter_sublist _)).sublist
        (List.filter_sublist _)
    have aux : ∀ ρ ∈ F, pick ρ.1 = ρ ∧ ρ.1 ∈ T.erase r0 := by
      intro ρ hρ
      obtain ⟨hmem,h2⟩ := List.mem_filter.mp hρ
      have hr : ρ.1 ∈ S := of_decide_eq_true (List.mem_filter.mp hmem).2
      obtain ⟨hpin,he2⟩ := Bool.and_eq_true_iff.mp h2
      obtain ⟨hn,he⟩ := pin_spec ρ hpin
      refine ⟨he, (List.Nodup.mem_erase_iff ht).mpr ⟨hn,?_⟩⟩
      apply (hpick ρ.1 hr hn).2.2.2
      rw [he]
      exact of_decide_eq_true he2
    have hcount : (F.map Prod.fst).length ≤ (T.erase r0).length := by
      apply length_le_of_subset
      · show List.Pairwise _ (List.map _ _)
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hF
        intro a b ha hb hne eq
        exact hne ((aux _ ha).1.symm.trans ((congrArg pick eq).trans (aux _ hb).1))
      · intro r hr
        obtain ⟨ρ,hρ,rfl⟩ := List.mem_map.mp hr
        exact (aux ρ hρ).2
    rw [List.length_map] at hcount
    exact Nat.le_trans hcount limit

end Twenty
open Twenty

/-- The boundary cases under the pure-row lemma. -/
theorem pins20 (hb : b = 41 ∨ b = 42) (hg : Groups f R) (hR : RigidNames p0 f)
    (hs : S.Nodup) (hlen : S.length = 40)
    (hpure : ∀ T : List (Fin m), T.Nodup → (∀ r ∈ T, Pure f R r) → T.length ≤ 3) :
    ∃ (pin : Fin m × Fin b → Bool) (r0 : Fin m) (U : List (Fin b)),
      (∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ pin ρ = true) ∧ U.Nodup ∧
      (∀ ρ ∈ restricted R S, pin ρ = true →
        2 ≤ ((cells f ρ).filter fun p => decide (p ∉ U)).length) ∧
      (((restricted R S).filter fun ρ =>
        pin ρ && decide (((cells f ρ).filter fun p => decide (p ∉ U)).length = 2))).length
        ≤ U.length + (42-b) := by
  letI : ∀ r : Fin m, Decidable (Pure f R r) := fun _ => Classical.propDecidable _
  let test := fun r => decide (Pure f R r)
  let T := S.filter test
  let N := S.filter fun r => !(test r)
  have ht : T.Nodup := hs.sublist (List.filter_sublist _)
  have hn : N.Nodup := hs.sublist (List.filter_sublist _)
  have hT : ∀ r ∈ T, Pure f R r := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hN : ∀ r ∈ N, ¬ Pure f R r := by
    intro r hr
    have h := (List.mem_filter.mp hr).2
    rw [Bool.not_eq_true'] at h
    exact of_decide_eq_false h
  have hl : T.length + N.length = S.length := filter_length test S
  have hp := hpure T ht hT
  have hex : ∃ r0 : Fin m, (0 < T.length → r0 ∈ T) := by
    by_cases pos : 0 < T.length
    · obtain ⟨r,hr⟩ := List.exists_mem_of_length_pos pos
      exact ⟨r,fun _ => hr⟩
    · obtain ⟨r,_⟩ := List.exists_mem_of_length_pos (show 0 < S.length by omega)
      exact ⟨r,fun h => (pos h).elim⟩
  obtain ⟨r0,hr0⟩ := hex
  have hexU : ∃ U : List (Fin b), U.Nodup ∧ U.length ≤ 2 ∧
      (T.erase r0).length ≤ U.length + (42-b) ∧ ∀ r ∈ N, ¬Failure f R r U := by
    by_cases t2 : 2 ≤ T.length
    · obtain ⟨U,hu,huL,hgood⟩ := remove_positions hb hg hR ht hn t2 (by omega) hT hN
      refine ⟨U,hu,by omega,?_,hgood⟩
      rw [List.length_erase_of_mem (hr0 (by omega))]
      omega
    · refine ⟨[],by simp,by simp,?_,?_⟩
      · by_cases pos : 0 < T.length
        · rw [List.length_erase_of_mem (hr0 pos)]
          omega
        · rw [List.length_eq_zero.mp (by omega : T.length = 0)]
          simp
      · intro r hr hbad
        apply hN r hr
        intro ρ hρ he
        have h := hbad ρ hρ he
        rwa [keep_nil] at h
  obtain ⟨U,hu,hsz,hlim,hgood⟩ := hexU
  have hsel : ∀ r ∈ S, r ≠ r0 → ∃ ρ ∈ R, ρ.1 = r ∧ 2 ≤ (keep U (cells f ρ)).length ∧
      ((keep U (cells f ρ)).length = 2 → r ∈ T) := by
    intro r hr he
    by_cases h : test r = true
    · have hrt : r ∈ T := List.mem_filter.mpr ⟨hr,h⟩
      have htpos : 0 < T.length := by
        by_cases pos : 0 < T.length
        · exact pos
        · rw [List.length_eq_zero.mp (by omega : T.length = 0)] at hrt
          exact (List.not_mem_nil _ hrt).elim
      obtain ⟨ρ,hρ,heq,h2⟩ := surviving_pair hb hg hR he (hT _ (hr0 htpos)) hsz
      exact ⟨ρ,hρ,heq,h2,fun _ => hrt⟩
    · have hrn : r ∈ N := List.mem_filter.mpr ⟨hr,by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr h⟩
      obtain ⟨ρ,hρ,heq,h3⟩ := big (hgood _ hrn)
      exact ⟨ρ,hρ,heq,by omega,fun h2 => by omega⟩
  obtain ⟨pin,hpin⟩ := Twenty.select p0 hg hu ht hlim hsel
  exact ⟨pin,r0,U,hpin⟩

#print axioms pins20
end BoundaryBridge
