import any_base

/-!
v0.15 §3. A second realization argument for rigid partitions.
The graph starts as a union of components. Swapping equally frequent
predecessors joins the components without breaking any local links.
-/
set_option autoImplicit false
open Multiplication
open scoped Classical
set_option linter.unusedSectionVars false
namespace Circuit

private theorem least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : ∃ m, m < n ∧ P m
    · obtain ⟨m, lt, hm⟩ := low
      exact ih m lt hm
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun lt => low ⟨m,lt,hm⟩)⟩

private theorem shrink {α : Type} {p q : α → Bool} {L : List α}
    (sub : ∀ v ∈ L, p v = true → q v = true) :
    (L.filter p).length ≤ (L.filter q).length ∧
    ((L.filter p).length = (L.filter q).length → ∀ v ∈ L, q v = true → p v = true) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨le, eq⟩ := ih (fun v hv => sub v (List.mem_cons_of_mem _ hv))
    have h := sub a (List.mem_cons_self _ _)
    cases ha : p a <;> cases hb : q a <;> simp [ha, hb] at h ⊢
    · exact ⟨le,eq⟩
    · exact ⟨by omega, fun h => by omega⟩
    · exact ⟨le,eq⟩

section Graph
variable {V α : Type} [DecidableEq V] {L : List α} {src dst : α → V}

def Cut (L : List α) (src dst : α → V) (P : V → Prop) : Prop :=
  ∀ e ∈ L, P (src e) ↔ P (dst e)

/-- In a balanced graph a set closed under predecessors is a union of components. -/
theorem cut_of_back (bal : (L.map src).Perm (L.map dst)) (P : V → Prop)
    (back : ∀ e ∈ L, P (dst e) → P (src e)) : Cut L src dst P := by
  let b : V → Bool := fun x => decide (P x)
  have sub : ∀ e ∈ L, b (dst e) = true → b (src e) = true := by
    simpa only [b,decide_eq_true_eq] using back
  have eq : ∀ (f : α → V), (L.filter (fun a => b (f a))).length =
      ((L.map f).filter b).length := by
    intro f
    rw [List.filter_map, List.length_map]
    rfl
  have same := (shrink sub).2 ((eq dst).trans ((bal.filter b).length_eq.symm.trans (eq src).symm))
  intro e he
  exact ⟨by simpa only [b,decide_eq_true_eq] using same e he,back e he⟩

def Connected (L : List α) (src dst : α → V) (o x : V) : Prop :=
  ∀ P, Cut L src dst P → P o → P x

theorem comp_cut (L : List α) (src dst : α → V) (o : V) :
    Cut L src dst (Connected L src dst o) := by
  intro e he
  exact ⟨fun h P c hp => (c e he).mp (h P c hp),fun h P c hp => (c e he).mpr (h P c hp)⟩

inductive Back (L : List α) (src dst : α → V) (o : V) : V → Nat → Prop
  | root : Back L src dst o o 0
  | step (e : α) (he : e ∈ L) {n : Nat} (h : Back L src dst o (dst e) n) :
      Back L src dst o (src e) (n+1)

/-- Weak connectivity suffices for the rank required in v0.14. -/
theorem tour [DecidableEq α] (bal : (L.map src).Perm (L.map dst))
    (o : V) (conn : ∀ x, Connected L src dst o x) :
    ∃ W, W.Perm L ∧ Recipe.Path src dst o W o := by
  have back : ∀ v, ∃ n, Back L src dst o v n := by
    intro v
    refine conn v _ (cut_of_back bal (fun u => ∃ n, Back L src dst o u n) ?_) ⟨0, .root⟩
    rintro e he ⟨n,h⟩
    exact ⟨n+1, .step e he h⟩
  obtain ⟨rank,h⟩ := Classical.axiomOfChoice (fun v => least (back v))
  refine Recipe.euler L bal.count_eq o rank ?_
  intro a _ ne
  have down : ∀ x n, Back L src dst o x n → x ≠ o →
      ∃ e ∈ L, src e = x ∧ rank (dst e) < n := by
    intro x n p hx
    cases p with
    | root => exact (hx rfl).elim
    | step e he p => exact ⟨e,he,rfl,Nat.lt_succ_of_le ((h _).2 _ p)⟩
  exact down _ _ (h _).1 ne

def exch (x y v : V) : V := if v = x then y else if v = y then x else v

theorem exch_invol (x y v : V) : exch x y (exch x y v) = v := by
  by_cases hx : v = x
  · subst v; by_cases h : y = x <;> simp [exch,h]
  · by_cases hy : v = y
    · subst v; simp [exch,hx]
    · simp [exch,hx,hy]

theorem exchange_count (x y : V) (same : (L.map src).count x = (L.map src).count y) :
    (L.map (exch x y ∘ src)).Perm (L.map src) := by
  have h : ∀ v, (L.map (exch x y ∘ src)).count v = (L.map src).count (exch x y v) := by
    intro v
    clear same
    induction L with
    | nil => rfl
    | cons a l ih =>
      have iff : exch x y (src a) = v ↔ src a = exch x y v := by
        constructor
        · intro h; rw [← h,exch_invol]
        · intro h; rw [h,exch_invol]
      simp only [List.map_cons, List.count_cons, Function.comp_apply, beq_iff_eq, iff, ih]
  rw [List.perm_iff_count]
  intro v
  rw [h]
  unfold exch
  split
  · subst v; exact same.symm
  · split
    · subst v; exact same
    · rfl

/-- Swapping two sources in different components can only join components. -/
theorem exchange_cut {x y : V} {X Y : V → Prop} (bal : (L.map src).Perm (L.map dst))
    (cx : Cut L src dst X) (hx : X x) (hy : ¬ X y) (mem : x ∈ L.map src)
    (cy : Cut L (exch x y ∘ src) dst Y) :
    (Y x ↔ Y y) ∧ Cut L src dst Y := by
  have imp : ∀ Z, Cut L (exch x y ∘ src) dst Z → Z x → Z y := by
    intro Z cz zx
    have both := cut_of_back bal (fun v => X v ∧ Z v) (by
      rintro d hd ⟨x',z'⟩
      have xd := (cx _ hd).mpr x'
      refine ⟨xd,?_⟩
      have yd : src d ≠ y := fun h => hy (h ▸ xd)
      have zd := (cz d hd).mpr z'
      by_cases xd' : src d = x
      · rw [xd']; exact zx
      · simpa [Function.comp,exch,xd',yd] using zd)
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    have z := (both _ he).mp (by rw [eq]; exact ⟨hx,zx⟩)
    have z' := (cz e he).mpr z.2
    simpa [Function.comp,exch,eq] using z'
  have heq : Y x ↔ Y y := by
    refine ⟨imp Y cy, ?_⟩
    exact fun h => Classical.byContradiction fun hn =>
      imp (fun v => ¬ Y v) (fun e he => not_congr (cy e he)) hn h
  refine ⟨heq,?_⟩
  intro e he
  refine Iff.trans ?_ (cy e he)
  by_cases he' : src e = x
  · simpa [Function.comp,exch,he'] using heq
  · by_cases h : src e = y
    · have hne : y ≠ x := fun h => hy (h.symm ▸ hx)
      simpa [Function.comp,exch,h,hne] using heq.symm
    · simp [Function.comp,exch,he',h]

/-- Among all admissible arrangements choose one with as few vertices
    outside the component of o as possible. -/
theorem saturate {β : Type} (o : V) (tag : V → β) (ok : (α → V) → Prop)
    (init : ok src) (bal : ∀ f, ok f → (L.map f).Perm (L.map dst))
    (cover : ∀ v, v ∈ L.map dst)
    (stable : ∀ f, ok f → ∀ x y, tag x = tag y → ok (exch x y ∘ f)) :
    ∃ f, ok f ∧ ∀ x y, tag x = tag y → Connected L f dst o x → Connected L f dst o y := by
  let missing := fun f : α → V => fun v => decide (¬Connected L f dst o v)
  let cost := fun f : α → V => ((L.map dst).filter (missing f)).length
  obtain ⟨_, ⟨f,hf,rfl⟩,min⟩ :=
    least (P := fun n => ∃ f, ok f ∧ cost f = n) ⟨_, src,init,rfl⟩
  refine ⟨f,hf,?_⟩
  intro x y same hx
  apply Classical.byContradiction
  intro hy
  let g := exch x y ∘ f
  have gx := (bal f hf).symm.subset (cover x)
  have pull := fun (P : V → Prop) (hp : Cut L g dst P) =>
    exchange_cut (bal f hf) (comp_cut L f dst o) hx hy gx hp
  have ge := min (cost g) ⟨g,stable f hf x y same,rfl⟩
  have sub : ∀ v ∈ L.map dst, missing g v = true → missing f v = true := by
    simp only [missing,decide_eq_true_eq]
    intro v _ hng hv
    exact hng fun P c ho => hv P (pull P c).2 ho
  obtain ⟨le,eq⟩ := shrink sub
  have absent := eq (Nat.le_antisymm le ge) y (cover y) (by simpa [missing] using hy)
  have inside : Connected L g dst o y := fun P c ho =>
    (pull P c).1.mp (hx P (pull P c).2 ho)
  exact (show ¬Connected L g dst o y from of_decide_eq_true absent) inside

end Graph


/-- Matching by row and degree. No hypothesis about an Euler ordering. -/
private theorem pair_by {V β : Type} [DecidableEq V] (p q : V → β)
    {L R : List V} (nd : L.Nodup) (bal : (L.map p).Perm (R.map q)) :
    ∃ f : V → V, (L.map f).Perm R ∧ ∀ t ∈ L, q (f t) = p t := by
  induction L generalizing R with
  | nil =>
    have l := bal.length_eq
    simp at l
    have emp := List.length_eq_zero.mp l.symm
    subst R
    exact ⟨id,.nil,by simp⟩
  | cons x L ih =>
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (bal.subset (List.mem_map_of_mem p (List.mem_cons_self _ _)))
    have hp := List.perm_cons_erase hy
    have h := bal.trans (hp.map q)
    rw [List.map_cons,List.map_cons,eq] at h
    obtain ⟨non, n⟩ := List.nodup_cons.mp nd
    obtain ⟨f,pf,hf⟩ := ih n h.cons_inv
    let g := fun a => if a = x then y else f a
    have same : ∀ a ∈ L, g a = f a := by
      intro a ma
      exact if_neg (show a ≠ x from fun h => non (h ▸ ma))
    refine ⟨g,?_,?_⟩
    · rw [List.map_cons,List.map_congr_left same, show g x = y from if_pos rfl]
      exact (pf.cons y).trans hp.symm
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ma
      · simpa [g] using eq
      · rw [same a ma]; exact hf _ ma

private theorem filtered_perm {V : Type} [DecidableEq V] {r : V → Bool}
    {L P : List V} (all : ∀ x, x ∈ L) (nl : L.Nodup) (np : P.Nodup)
    (h : ∀ v, r v = true ↔ v ∈ P) : (L.filter r).Perm P := by
  apply Recipe.perm_of_nodup _ np
  · intro a
    simp [all,h]
  · exact nl.sublist (List.filter_sublist _)

private theorem match_links {V : Type} [DecidableEq V] {L I J : List V}
    (all : ∀ x, x ∈ L) (nl : L.Nodup) (ni : I.Nodup) (nj : J.Nodup)
    {f : V → V} (perm : (L.map f).Perm L) (key : ∀ x, f x ∈ J ↔ x ∈ I) :
    (I.map f).Perm J := by
  let b := fun t => decide (t ∈ J)
  have hf := perm.filter b
  rw [List.filter_map] at hf
  have a : (L.filter (b ∘ f)).Perm I :=
    filtered_perm all nl ni (fun v => by simp [b,key])
  have b' : (L.filter b).Perm J := filtered_perm all nl nj (fun v => by simp [b])
  exact ((a.symm.map f).trans hf).trans b'

abbrev Edge (V : Type) := V × V

def edges {V : Type} (T : List V) (links : List (Edge V)) :=
  (T.map fun v => (v,v)) ++ links

theorem dsts {V : Type} (T : List V) (H : List (Edge V)) :
    (edges T H).map Prod.snd = T ++ H.map Prod.snd := by
  simp [edges,Function.comp_def]

theorem srcs {V : Type} (T : List V) (H : List (Edge V)) (f : V → V) :
    (edges T H).map (fun e => f e.1) = T.map f ++ (H.map Prod.fst).map f := by
  simp [edges,Function.comp_def]


section Blocks
variable {V S : Type} [DecidableEq V] {T : List V} {H : List (Edge V)}
    {row next : V → S}

def slot (row : V → S) (H : List (Edge V)) (v : V) : S × Bool :=
  (row v,decide (v ∈ H.map Prod.fst))
def tag (next : V → S) (H : List (Edge V)) (v : V) : S × Bool :=
  (next v,decide (v ∈ H.map Prod.snd))

/-- Link (x,y) means that y immediately precedes x in its ordered block.
The last element is the representative. In the slots for incoming scenes
the first element takes a representative. Other slots have multiplicity two.
The theorem only uses the following local consequences of a block ordering. -/
structure Blocks (T : List V) (H : List (Edge V)) (row next : V → S) : Prop where
  cover : ∀ x, x ∈ T
  nodup : T.Nodup
  later : (H.map Prod.fst).Nodup
  earlier : (H.map Prod.snd).Nodup
  same : ∀ e ∈ H, row e.1 = row e.2
  wide : ∀ r, ∃ e ∈ H, row e.1 = r ∧ e.2 ∉ H.map Prod.fst
  quota : (T.map (slot row H)).Perm (T.map (tag next H))

def Fits (T : List V) (H : List (Edge V)) (row next : V → S) (src : Edge V → V) : Prop :=
  ((edges T H).map src).Perm ((edges T H).map Prod.snd) ∧
    ∃ f : V → V, (∀ x, tag next H (f x) = slot row H x) ∧ ∀ e, src e = f e.1

theorem initial (B : Blocks T H row next) :
    ∃ src, Fits T H row next src := by
  obtain ⟨f,p,h⟩ := pair_by (slot row H) (tag next H) B.nodup B.quota
  have hf := fun x => h x (B.cover x)
  refine ⟨fun e => f e.1,?_,f,hf,fun _ => rfl⟩
  rw [srcs,dsts]
  refine p.append (match_links B.cover B.nodup B.later B.earlier p ?_)
  intro x
  have e := congrArg Prod.snd (hf x)
  simpa [tag,slot] using e

theorem stable (B : Blocks T H row next) (src : Edge V → V) (F : Fits T H row next src)
    (x y : V) (eq : tag next H x = tag next H y) :
    Fits T H row next (exch x y ∘ src) := by
  obtain ⟨bal,f,k,u⟩ := F
  have same : ((edges T H).map src).count x = ((edges T H).map src).count y := by
    rw [bal.count_eq x,bal.count_eq y,dsts,List.count_append,List.count_append,
      Recipe.count_nodup B.nodup,Recipe.count_nodup B.nodup,if_pos (B.cover x),
      if_pos (B.cover y),Recipe.count_nodup B.earlier,Recipe.count_nodup B.earlier]
    have h : x ∈ H.map Prod.snd ↔ y ∈ H.map Prod.snd := by
      simpa [tag] using congrArg Prod.snd eq
    simp only [h]
  refine ⟨(exchange_count x y same).trans bal,exch x y ∘ f,?_,?_⟩
  · intro a
    rw [← k a, Function.comp_apply]
    generalize f a = v
    unfold exch
    split
    · subst v; exact eq.symm
    · split
      · subst v; exact eq
      · rfl
  · intro e; rw [Function.comp_apply,u,Function.comp_apply]

theorem diag (B : Blocks T H row next) (x : V) : (x,x) ∈ edges T H :=
  List.mem_append_left _ (List.mem_map_of_mem (fun v => (v,v)) (B.cover x))

theorem coalesce (B : Blocks T H row next) (o : V) :
    ∃ src, Fits T H row next src ∧
      ∀ x y, Connected (edges T H) src Prod.snd o x → row y = next x →
        Connected (edges T H) src Prod.snd o y := by
  obtain ⟨a,ia⟩ := initial B
  obtain ⟨src,F,sat⟩ := saturate (L := edges T H) (dst := Prod.snd)
    o (tag next H) (Fits T H row next) ia (fun _ f => f.1)
    (fun v => List.mem_map_of_mem Prod.snd (diag B v)) (stable B)
  obtain ⟨_,f,k,u⟩ := F
  refine ⟨src, ⟨by assumption,f,k,u⟩, ?_⟩
  let C := Connected (edges T H) src Prod.snd o
  have on : ∀ v, C (f v) ↔ C v := by
    intro v
    have h := comp_cut (edges T H) src Prod.snd o (v,v) (diag B v)
    rw [u] at h
    exact h
  intro x y hx hy
  obtain ⟨e,he,r,first⟩ := B.wide (next x)
  have ke : tag next H (f e.1) = (next x,true) := by
    rw [k]; simp [slot,r,List.mem_map_of_mem Prod.fst he]
  have kf : tag next H (f e.2) = (next x,false) := by
    rw [k]; simp [slot,← B.same e he,r,first]
  have bridge : C (f e.1) ↔ C (f e.2) := by
    have h := comp_cut (edges T H) src Prod.snd o e (List.mem_append_right _ he)
    rw [u] at h
    exact h.trans (on _).symm
  have both : C (f e.1) ∧ C (f e.2) := by
    by_cases q : x ∈ H.map Prod.snd
    · have t := sat x (f e.1) (by rw [ke];simp [tag,q]) hx
      exact ⟨t,bridge.mp t⟩
    · have t := sat x (f e.2) (by rw [kf];simp [tag,q]) hx
      exact ⟨bridge.mpr t,t⟩
  apply (on y).mp
  by_cases q : y ∈ H.map Prod.fst
  · exact sat _ _ (by rw [ke,k]; simp [slot,hy,q]) both.1
  · exact sat _ _ (by rw [kf,k]; simp [slot,hy,q]) both.2
end Blocks


section Readout
variable {S Q D : Type} [DecidableEq S] [DecidableEq Q]
    {A : Machine S Q D} {T : List (S × Q)} {H : List (Edge (S × Q))}

def nxt (A : Machine S Q D) (v : S × Q) := A.next v.1 v.2

/-- This is a property of the partition alone. No word occurs in it. -/
def UniqueNames (H : List (Edge (S × Q))) (anchor : Q) : Prop :=
  ∀ σ : Q → S → S, (∀ r, σ anchor r = r) → (∀ p r t, σ p r = σ p t → r = t) →
    (∀ e ∈ H, σ e.1.2 e.1.1 = σ e.2.2 e.2.1) → ∀ p r, σ p r = r

theorem legal (B : Blocks T H Prod.fst (nxt A))
    {src : Edge (S × Q) → S × Q} (F : Fits T H Prod.fst (nxt A) src) :
    ∀ e ∈ edges T H, A.next (src e).1 (src e).2 = e.2.1 := by
  obtain ⟨_,f,k,u⟩ := F
  intro e he
  have row : e.1.1 = e.2.1 := by
    rcases List.mem_append.mp he with hm | hm
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
      rfl
    · exact B.same _ hm
  rw [u,← row]
  exact congrArg Prod.fst (k e.1)

/-- An Euler tour of scene transitions is read as the digits at its sources
    followed by the digit at its final vertex. -/
def readWord (src : Edge (S × Q) → S × Q) (L : List (Edge (S × Q))) (z : S × Q) :=
  (L.map fun e => (src e).2) ++ [z.2]

theorem path_word {src : Edge (S × Q) → S × Q}
    {L : List (Edge (S × Q))} {x z : S × Q}
    (path : Recipe.Path src Prod.snd x L z)
    (law : ∀ e ∈ L, A.next (src e).1 (src e).2 = e.2.1) :
    trans A x.1 (readWord src L z) = L.map (fun e => (src e,e.2.2)) := by
  induction L generalizing x with
  | nil => rfl
  | cons e L ih =>
    have a := path.1
    have b := path.2
    have h := ih b (fun e he => law _ (List.mem_cons_of_mem _ he))
    have first : ∃ w, readWord src L z = e.2.2 :: w := by
      cases L with
      | nil =>
        have e' : e.2 = z := b
        subst z; exact ⟨[], rfl⟩
      | cons d L =>
        have e' : src d = e.2 := b.1
        exact ⟨readWord src L z,by simp [readWord,e']⟩
    obtain ⟨w,hw⟩ := first
    have t := law _ (List.mem_cons_self _ _)
    subst x
    rw [hw] at h
    change trans _ _ ((src e).2 :: readWord src L z) = _
    rw [hw,Multiplication.trans,t,h,List.map_cons]

theorem reach_all {A : Machine S Q D} {o : S × Q} (good : Good A o.1)
    (zero : nxt A o = o.1) (C : S × Q → Prop) (start : C o)
    (step : ∀ x y, C x → y.1 = nxt A x → C y) : ∀ v, C v := by
  have h : ∀ w : List Q, ∀ s, (∀ p, C (s,p)) → ∀ q, C (run A s w,q) := by
    intro w
    induction w with
    | nil => intro s hs; exact hs
    | cons p _ ih =>
      intro s hs
      exact ih (A.next s p) (fun q => step _ _ (hs p) rfl)
  intro v
  obtain ⟨w,hw⟩ := good.reach v.1
  have ok := h w o.1 (fun q => step o _ start zero.symm) v.2
  rw [hw] at ok
  exact ok

/-- The generic single/double criterion with an ordered-link certificate.
The count of groups of an ordered partition is the number of scenes minus
the number of links. -/
theorem realize {o : S × Q} (good : Good A o.1) (zero : nxt A o = o.1)
    (states : List S) (nd : states.Nodup) (all : ∀ r, r ∈ states)
    (B : Blocks T H Prod.fst (nxt A)) {anchor : Q} (rig : UniqueNames H anchor) :
    ∃ w, w.length = 1 + T.length + H.length ∧ EnoughByAnswer A o.1 w := by
  obtain ⟨src,F,merge⟩ := coalesce B o
  have conn := reach_all good zero (Connected (edges T H) src Prod.snd o)
    (fun _ _ h => h) merge
  obtain ⟨W,perm,path⟩ := tour F.1 o conn
  have law := legal B F
  have obs := path_word path (fun e he => law _ (perm.subset he))
  let w := readWord src W o
  have seen : ∀ e ∈ edges T H, (src e,e.2.2) ∈ trans A o.1 w := by
    intro e he
    unfold w
    rw [obs]
    exact List.mem_map_of_mem _ (perm.symm.subset he)
  refine ⟨w,?_,enough_of_rigid good.differ states nd all ?_ (s := anchor) ?_⟩
  · simp only [w,readWord,List.length_append,List.length_map,perm.length_eq,edges,
      List.length_cons,List.length_nil]
    omega
  · intro t
    obtain ⟨e,he,hs⟩ := List.mem_map.mp (F.1.symm.subset
      (List.mem_map_of_mem Prod.snd (diag B t)))
    change src e = t at hs
    exact ⟨e.2.2,by rw [← hs]; exact seen e he⟩
  · intro σ fixed inj link
    apply rig σ fixed inj
    intro e he
    have hm : e ∈ edges T H := List.mem_append_right _ he
    have hd := diag B e.1
    have same : src (e.1,e.1) = src e := by
      obtain ⟨f,_,u⟩ := F.2
      rw [u,u]
    have d : (src e,e.1.2) ∈ trans A o.1 w := by rw [← same]; exact seen _ hd
    have t := link (src e) e.1.2 e.2.2 d (seen _ hm)
    rw [law e hm] at t
    rw [show e.1.1 = e.2.1 from B.same e he]
    exact t
end Readout


/-- v0.15 §3 for multiplication in arbitrary radix: slots and scenes must
have matching multiplicities for each (row, single/double) pair. -/
theorem times_blocks {b m G : Nat} (hm : 0 < m) (hb : m ≤ b)
    {H : List (Edge (Fin m × Fin b))}
    (B : Blocks (Recipe.scenes b m hm hb) H Prod.fst (nxt (times b m hm hb)))
    {anchor : Fin b} (rig : UniqueNames H anchor) (size : G + H.length = m*b) :
    ∃ w, w.length = 1 + 2*m*b - G ∧ EnoughByAnswer (times b m hm hb) ⟨0,hm⟩ w := by
  let o : Fin m × Fin b := (⟨0,hm⟩,⟨0,by omega⟩)
  have zero : nxt (times b m hm hb) o = o.1 := by
    apply Fin.ext
    show (m*0 + 0)/b = 0
    simp
  obtain ⟨w, len, good⟩ := realize (o := o) (times_good b m hm hb) zero
    (digits m) (digits_nodup m) (mem_digits m) B rig
  refine ⟨w,?_,good⟩
  simp only [Recipe.scenes,List.length_map,List.length_range,Nat.mul_comm b m] at len
  rw [Nat.mul_assoc 2 m b]
  omega

#print axioms times_blocks

section Quotas
variable {V S : Type} [DecidableEq V] [DecidableEq S]
  {T : List V} {H : List (Edge V)} {row next : V → S}

private theorem eq_test {α : Type} [DecidableEq α] (a b : α) :
    @BEq.beq α instBEqOfDecidableEq a b = decide (a=b) := rfl

private theorem count_tagged (T R : List V) (f : V → S) (r : S) (b : Bool) :
    @List.count (S × Bool) instBEqOfDecidableEq (r,b)
      (T.map (fun v => (f v, decide (v ∈ R)))) =
    ((T.filter fun v => if b then decide (v ∈ R) else decide (v ∉ R)).map f).count r := by
  induction T with
  | nil => rfl
  | cons v T ih =>
    by_cases h : v ∈ R <;> cases b <;>
      simp [List.count_cons,h,ih,eq_test] at *

private theorem count_all (T R : List V) (f : V → S) (r : S) :
    ((T.filter fun v => decide (v ∉ R)).map f).count r +
      ((T.filter fun v => decide (v ∈ R)).map f).count r = (T.map f).count r := by
  induction T with
  | nil => rfl
  | cons v T ih =>
    by_cases h : v ∈ R <;>
      simp [List.filter_cons, List.map_cons, List.count_cons, h] at * <;> omega

/-- More convenient input for the slot quota: equal row populations,
and one representative per block with the right target-row counts. -/
theorem quota (all : ∀ x, x ∈ T) (nd : T.Nodup)
    (ni : (H.map Prod.fst).Nodup) (nj : (H.map Prod.snd).Nodup)
    (same : ∀ e ∈ H, row e.1 = row e.2)
    (flat : (T.map row).Perm (T.map next))
    (single : ((T.filter fun v => decide (v ∉ H.map Prod.snd)).map row).Perm
      ((T.filter fun v => decide (v ∉ H.map Prod.snd)).map next)) :
    (T.map (slot row H)).Perm (T.map (tag next H)) := by
  let I := H.map Prod.fst
  let J := H.map Prod.snd
  have fi : (T.filter fun v => decide (v ∈ I)).Perm I :=
    filtered_perm all nd ni (fun _ => decide_eq_true_iff)
  have fj : (T.filter fun v => decide (v ∈ J)).Perm J :=
    filtered_perm all nd nj (fun _ => decide_eq_true_iff)
  have eq : I.map row = J.map row := by
    simp only [I,J,List.map_map]
    exact List.map_congr_left same
  rw [List.perm_iff_count]
  rintro ⟨r,b⟩
  have two := (fi.map row).count_eq r
  rw [eq,← (fj.map row).count_eq r] at two
  have one := single.count_eq r
  have tot := flat.count_eq r
  have hi := count_all T I row r
  have hj := count_all T J row r
  have hk := count_all T J next r
  unfold slot tag
  refine (count_tagged T I row r b).trans (Eq.trans ?_ (count_tagged T J next r b).symm)
  dsimp only [I,J] at *
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

end Quotas
#print axioms quota
end Circuit




namespace Circuit

/-- The pair of next carry and output digit records the quotient and
remainder of m*d+r by b. It therefore permutes the list of all scenes. -/
theorem times_flat {b m : Nat} (hm : 0 < m) (hb : m ≤ b) :
    ((Recipe.scenes b m hm hb).map Prod.fst).Perm
      ((Recipe.scenes b m hm hb).map (nxt (times b m hm hb))) := by
  let A := times b m hm hb
  let T := Recipe.scenes b m hm hb
  let f : Fin m × Fin b → Fin m × Fin b := fun v => (A.next v.1 v.2,A.out v.1 v.2)
  have inj : ∀ v w, f v = f w → v = w := by
    intro v w e
    have a : (m * v.2.val + v.1.val) / b = (m * w.2.val + w.1.val) / b :=
      congrArg (fun z => z.1.val) e
    have d : (m * v.2.val + v.1.val) % b = (m * w.2.val + w.1.val) % b :=
      congrArg (fun z => z.2.val) e
    have h : m * v.2.val + v.1.val = m * w.2.val + w.1.val := by
      calc
        _ = _ := (Nat.div_add_mod (m * v.2.val + v.1.val) b).symm
        _ = _ := by rw [a,d,Nat.div_add_mod]
    apply Prod.ext
    · apply Fin.ext
      have h1 := congrArg (fun k => k % m) h
      simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt v.1.isLt,Nat.mod_eq_of_lt w.1.isLt] using h1
    · apply Fin.ext
      have h2 := congrArg (fun k => k / m) h
      simpa only [Nat.mul_add_div hm,Nat.div_eq_of_lt v.1.isLt,Nat.div_eq_of_lt w.1.isLt,Nat.add_zero] using h2
  have nd : T.Nodup := Recipe.scenes_nodup _ _ hm hb
  have full : ∀ x, x ∈ T := Recipe.scenes_all _ _ hm hb
  have perm : T.Perm (T.map f) := by
    apply Recipe.perm_of_nodup nd
    · refine List.pairwise_map.mpr ?_
      exact List.Pairwise.imp_of_mem (fun _ _ h e => h (inj _ _ e)) nd
    · intro v
      refine ⟨fun hv => List.mem_map.mpr ?_,fun _ => full v⟩
      exact surjective_of_injective T nd f (fun _ _ => full _) (fun _ _ _ _ => inj _ _) v hv
  have h := perm.map Prod.fst
  rw [List.map_map] at h
  exact h

#print axioms times_flat
end Circuit
