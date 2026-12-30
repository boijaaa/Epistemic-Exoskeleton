import FlowBins

/-! §2. From a group-level integral flow to an Euler trail on scenes.
N and Q are lists up to permutation. N.count (B,D) counts distinct scenes,
Q.count (B,D) further uses. Neither list specifies any within-group wiring. -/

namespace Flow
open Multiplication

variable {V K : Type} [DecidableEq V]

/-- The five flow constraints. The edge set is precisely the support of N. -/
structure Network (L D : List V) (f : V → V) (row next : V → K)
    (A Z : V) (N Q : List (V × V)) : Prop where
  first : A ∈ D
  last : Z ∈ D
  targets : ∀ e ∈ N, e.2 ∈ D
  support : ∀ e ∈ Q, e ∈ N
  quota : (L.map (fun x => (f x,next x))).Perm (N.map (fun e => (e.1,row e.2)))
  capacity : ∀ k : V, (L.map f).count k ≤ (Q.map Prod.snd).count k + 1
  balance : (Z::(N ++ Q).map Prod.fst).Perm (A::(N ++ Q).map Prod.snd)
  connected : ∀ P : V → Prop, (∀ e ∈ N, P e.1 ↔ P e.2) → P A → ∀ k ∈ D, P k

/-- Matching two lists by tags when the list of keys has no repeats. -/
private theorem assign {U B : Type} [DecidableEq U] [Inhabited U]
    (p : V → B) (q : U → B) {L : List V} {R : List U}
    (nd : L.Nodup) (bal : (L.map p).Perm (R.map q)) :
    ∃ h : V → U, (L.map h).Perm R ∧ ∀ x ∈ L, q (h x) = p x := by
  induction L generalizing R with
  | nil =>
    have len := bal.length_eq
    simp at len
    have emp := List.length_eq_zero.mp len.symm
    subst R
    exact ⟨fun _ => default,.nil,by simp⟩
  | cons x L ih =>
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (bal.subset (List.mem_map_of_mem p (List.mem_cons_self _ _)))
    have hp := List.perm_cons_erase hy
    have b := bal.trans (hp.map q)
    rw [List.map_cons,List.map_cons,eq] at b
    obtain ⟨non, n⟩ := List.nodup_cons.mp nd
    obtain ⟨h,ph,hh⟩ := ih n b.cons_inv
    let g := fun a => if a = x then y else h a
    have same : ∀ a ∈ L, g a = h a := by
      intro a ma
      exact if_neg (show a ≠ x from fun e => non (e ▸ ma))
    refine ⟨g,?_,?_⟩
    · rw [List.map_cons,List.map_congr_left same, show g x = y from if_pos rfl]
      exact (ph.cons y).trans hp.symm
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ma
      · simpa [g] using eq
      · rw [same a ma]; exact hh _ ma

omit [DecidableEq V] in
private theorem lift_occurrences {U : Type} {h : V → U} {L : List V}
    {Q : List U} (support : ∀ e ∈ Q, e ∈ L.map h) :
    ∃ S : List V, S.map h = Q := by
  induction Q with
  | nil => exact ⟨[],rfl⟩
  | cons e Q ih =>
    obtain ⟨x,_,hx⟩ := List.mem_map.mp (support e (List.mem_cons_self _ _))
    obtain ⟨S,hs⟩ := ih (fun y hy => support y (List.mem_cons_of_mem _ hy))
    exact ⟨x::S,by rw [List.map_cons,hx,hs]⟩

variable {L D : List V} {f : V → V} {row next : V → K} {A Z : V} {N Q : List (V × V)}

theorem Network.assign_scenes (h : Network L D f row next A Z N Q)
    (nd : L.Nodup) (full : ∀ x, x ∈ L) :
    ∃ (g : V → V) (S : List V), (∀ x, g x ∈ D) ∧ (∀ x, row (g x) = next x) ∧
      (L.map (fun x => (f x,g x))).Perm N ∧ S.map (fun x => (f x,g x)) = Q := by
  letI : Inhabited V := ⟨A⟩
  obtain ⟨t,p,c⟩ := assign _ _ nd h.quota
  let g := fun x => (t x).2
  have e : (fun x => (f x,g x)) = t := by
    funext x
    exact Prod.ext (congrArg Prod.fst (c x (full x))).symm rfl
  obtain ⟨S,s⟩ := lift_occurrences (fun y hy => p.symm.subset (h.support y hy))
  refine ⟨g,S,fun x => h.targets (t x) (p.subset (List.mem_map_of_mem _ (full x))),
    fun x => congrArg Prod.snd (c x (full x)),?_,?_⟩
  · rw [e]; exact p
  · rw [e]; exact s

/-- In any non-singleton start group some extra outgoing stub is available,
unless the terminal stub already makes up the difference. -/
theorem right_stubs {S : List V} {g : V → V}
    (full : ∀ x, x ∈ L) (af : f A = A) (zf : f Z = Z)
    (bal : (Z::(L ++ S).map f).Perm (A::(L ++ S).map g))
    (cap : ∀ k, (L.map f).count k ≤ (S.map g).count k + 1) :
    ∃ (a : V) (R : List V), f a = A ∧ (Z::(L ++ S)).Perm (a::R) ∧
      ((L ++ S).map g).Perm (R.map f) ∧
      (∀ x, 2 ≤ (bin f (f x) L).length → x ∈ R) := by
  have select : ∃ a R, f a = A ∧ (Z::(L ++ S)).Perm (a::R) ∧
      (∀ x, 2 ≤ (bin f (f x) L).length → x ∈ R) := by
    by_cases avail : ∃ a ∈ Z::S, f a = A
    · obtain ⟨a,ha,fa⟩ := avail
      have p : (Z::(L ++ S)).Perm (a::(L ++ (Z::S).erase a)) :=
        List.perm_middle.symm.trans (((List.perm_cons_erase ha).append_left L).trans List.perm_middle)
      exact ⟨a,_,fa,p,fun x _ => List.mem_append_left _ (full x)⟩
    · have tiny : (L.map f).count A ≤ 1 := by
        have none : A ∉ (Z::S).map f := fun hm => avail (List.mem_map.mp hm)
        have miss := List.count_eq_zero.mpr none
        rw [List.map_cons,zf,List.count_cons] at miss
        have b := bal.count_eq A
        simp only [List.count_cons,List.map_append,List.count_append,beq_self_eq_true,if_true] at b
        have want := cap A
        by_cases pos : 0 < (S.map g).count A
        · obtain ⟨x,_,eq⟩ := Recipe.mem_of_count_pos pos
          have ex : 0 < (L.map g).count A := eq ▸ Recipe.count_pos_of_mem (f := g) (full x)
          omega
        · omega
      have ha : A ∈ Z::(L ++ S) := List.mem_cons_of_mem _ (List.mem_append_left _ (full A))
      refine ⟨A,_,af,List.perm_cons_erase ha,?_⟩
      intro x hx
      have ne : x ≠ A := by
        intro e
        rw [e,af,bin_size] at hx
        omega
      exact (List.mem_erase_of_ne ne).mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (full x)))
  obtain ⟨a,R,fa,p,c⟩ := select
  have b := p.map f
  rw [List.map_cons,List.map_cons,fa,zf] at b
  exact ⟨a,R,fa,p,(bal.symm.trans b).cons_inv,c⟩

/-- Open-trail version of the Euler theorem, by rotating just past one
distinguished copy of the extra edge from Z to a. -/
theorem trail {E : List (V × V)} {a z : V}
    (bal : (z::E.map Prod.fst).Perm (a::E.map Prod.snd))
    (conn : ∀ P : V → Prop, (∀ e ∈ E, P e.1 ↔ P e.2) → P a → ∀ x, P x) :
    ∃ W, W.Perm E ∧ Recipe.Path Prod.fst Prod.snd a W z := by
  let T := (z,a)::E
  have eq : (T.map Prod.fst).Perm (T.map Prod.snd) := bal
  have all : ∀ x, Circuit.Connected T Prod.fst Prod.snd a x := by
    intro x P cl ha
    exact conn P (fun e he => cl e (List.mem_cons_of_mem _ he)) ha x
  obtain ⟨W,p,h⟩ := Circuit.tour eq a all
  have m : (z,a) ∈ W := p.symm.subset (List.mem_cons_self _ _)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  obtain ⟨v,hl,hr⟩ := Recipe.path_split h
  have e : z = v := hr.1
  subst v
  have t : (l ++ r).Perm E := (List.perm_middle.symm.trans p).cons_inv
  exact ⟨r ++ l,List.perm_append_comm.trans t,Recipe.path_append hr.2 hl⟩

/-- Realization of every feasible group-level flow, before it is read as a word.
The last clause implies that the induced partition is no finer than f. -/
theorem Network.trail_of_flow (h : Network L D f row next A Z N Q)
    (dn : D.Nodup) (ff : ∀ x, f x ∈ D) (fix : ∀ k ∈ D, f k = k)
    (same : ∀ u, row (f u) = row u)
    (nd : L.Nodup) (full : ∀ x, x ∈ L) :
    ∃ (a : V) (W : List (V × V)), f a = A ∧ Recipe.Path Prod.fst Prod.snd a W Z ∧
      W.length = L.length + Q.length ∧
      (∀ x, x ∈ W.map Prod.fst) ∧
      (∀ e ∈ W, next e.1 = row e.2) ∧
      (∀ x u v, (x,u) ∈ W → (x,v) ∈ W → f u = f v) ∧
      ∀ c : V → Prop, (∀ x u v, (x,u) ∈ W → (x,v) ∈ W → (c u ↔ c v)) →
        ∀ u v, f u = f v → (c u ↔ c v) := by
  obtain ⟨g,S,gg,law,p,q⟩ := h.assign_scenes nd full
  have bal : (Z::(L ++ S).map f).Perm (A::(L ++ S).map g) := by
    have total := p.append (List.Perm.of_eq q)
    rw [← List.map_append] at total
    have lf := (total.map Prod.fst).cons Z
    have rt := (total.map Prod.snd).cons A
    rw [List.map_map] at lf rt
    exact lf.trans (h.balance.trans rt.symm)
  have cap : ∀ k, (L.map f).count k ≤ (S.map g).count k + 1 := by
    intro k
    have c := h.capacity k
    rw [← q,List.map_map] at c
    exact c
  obtain ⟨a,R,af,rp,pair,cover⟩ := right_stubs full (fix A h.first) (fix Z h.last) bal cap
  obtain ⟨E,es,ed,legal,prop⟩ := glue dn ff gg nd full pair
    (fun k => by rw [bin_size,bin_size]; exact cap _) cover
  have seen : ∀ x, x ∈ E.map Prod.fst :=
    fun x => es.symm.subset (List.mem_append_left _ (full x))
  have conn : ∀ P : V → Prop, (∀ e ∈ E, P e.1 ↔ P e.2) → P a → ∀ x, P x := by
    intro P cut ha x
    have link := prop P (fun i u v hu hv => (cut _ hu).symm.trans (cut _ hv))
    have same : ∀ u, P u ↔ P (f u) := fun u => link _ _ (fix _ (ff u)).symm
    apply (same x).mpr
    apply h.connected P _ (af ▸ (same a).mp ha) _ (ff x)
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (p.symm.subset he)
    obtain ⟨⟨j,y⟩,hm,ej⟩ := List.mem_map.mp (seen i)
    change j = i at ej
    subst j
    change P (f i) ↔ P (g i)
    rw [legal _ hm]
    exact (same i).symm.trans ((cut _ hm).trans (same y))
  have eb := (es.cons Z).trans (rp.trans (ed.symm.cons a))
  obtain ⟨W,t,hp⟩ := trail eb conn
  have len := es.length_eq
  rw [List.length_map,List.length_append] at len
  have qs := congrArg List.length q
  rw [List.length_map] at qs
  refine ⟨a,W,af,hp,by rw [t.length_eq,len,qs],fun x => (t.symm.map _).subset (seen x),
    ?_,?_,?_⟩
  · intro e he
    rw [← law,legal e (t.subset he),same]
  · intro x u v hu hv
    exact (legal _ (t.subset hu)).symm.trans (legal _ (t.subset hv))
  · intro c hc
    exact prop c (fun x u v hu hv => hc x u v (t.symm.subset hu) (t.symm.subset hv))

end Flow
