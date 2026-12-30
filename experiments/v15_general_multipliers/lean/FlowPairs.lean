import Circuit

/-! §2. Prescribed degrees of a connected bipartite multigraph.
Lists stand for multisets of stubs. The proof removes a leaf, or two
surplus stubs when both sides have minimum degree at least two. -/

namespace Flow
open Multiplication

variable {V : Type} [DecidableEq V]

/-- Pair all stubs so that equal colors along edges force all right vertices
to have the same color. Equivalently, left neighbors identify their right ends. -/
def Tied (E : List (V × V)) : Prop :=
  ∀ (c : V → Prop), (∀ x u v, (x,u) ∈ E → (x,v) ∈ E → (c u ↔ c v)) →
    ∀ u ∈ E.map Prod.snd, ∀ v ∈ E.map Prod.snd, c u ↔ c v

omit [DecidableEq V] in
theorem tied_cons {E : List (V × V)} {x y : V} (h : Tied E)
    (keep : x ∈ E.map Prod.fst ∨ y ∈ E.map Prod.snd) : Tied ((x,y)::E) := by
  intro c hc
  have old := h c (fun i a b ha hb => hc i a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
  have next : ∀ u ∈ ((x,y)::E).map Prod.snd, c u ↔ c y := by
    intro u hu
    rcases List.mem_cons.mp hu with e | hu2
    · rw [e]
    · rcases keep with keep | keep
      · obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp keep
        exact (old _ hu2 b (List.mem_map_of_mem Prod.snd hm)).trans
          (hc a b y (List.mem_cons_of_mem _ hm) (List.mem_cons_self _ _))
      · exact old _ hu2 _ keep
  exact fun u hu v hv => (next u hu).trans (next v hv).symm

/-- One distinct stub for each vertex, followed by its remaining stubs. -/
structure Stock (U S : List V) : Prop where
  nd : U.Nodup
  sub : ∀ x ∈ S, x ∈ U

omit [DecidableEq V] in
theorem Stock.tail {U S : List V} {x : V} (s : Stock U (x::S)) : Stock U S :=
  ⟨s.nd, fun y hy => s.sub y (List.mem_cons_of_mem x hy)⟩

theorem Stock.leaf {U S : List V} (s : Stock U S) (x : V) (abs : x ∉ S) :
    Stock (U.erase x) S := by
  refine ⟨s.nd.erase _, ?_⟩
  intro y hy
  have n : y ≠ x := by intro e; subst y; exact abs hy
  exact (List.mem_erase_of_ne n).mpr (s.sub y hy)

theorem Stock.many {U S : List V} (s : Stock U S) (n : 2 ≤ U.length + S.length)
    (x : V) (hx : x ∈ U) (abs : x ∉ S) : 2 ≤ U.length := by
  have pos := List.length_pos_of_mem hx
  cases S with
  | nil => simp at n; exact n
  | cons y S =>
    have hy : y ∈ U := s.sub y (List.mem_cons_self _ _)
    have ne : y ≠ x := by intro h; subst y; exact abs (List.mem_cons_self _ _)
    have he := List.length_pos_of_mem ((List.mem_erase_of_ne ne).mpr hy)
    rw [List.length_erase_of_mem hx] at he
    omega

theorem Stock.full {U S : List V} (s : Stock U S)
    (h : ¬ ∃ x ∈ U, x ∉ S) : U.length ≤ S.length :=
  length_le_of_subset U S s.nd (fun x hx => Classical.byContradiction fun h' => h ⟨x,hx,h'⟩)

/-- The connected bipartite degree lemma. Left and right indices are two
separate copies of the same type. Edges may have multiplicity. -/
theorem bipartite {U S W T : List V} (l : Stock U S) (r : Stock W T)
    (eq : U.length + S.length = W.length + T.length)
    (room : U.length + W.length ≤ U.length + S.length + 1) :
    ∃ E : List (V × V), (E.map Prod.fst).Perm (U ++ S) ∧
      (E.map Prod.snd).Perm (W ++ T) ∧ Tied E := by
  generalize h : U.length + S.length = n
  induction n using Nat.strongRecOn generalizing U S W T with
  | ind n ih =>
    by_cases small : n ≤ 1
    · have a : (U ++ S).length = n := by rw [List.length_append,h]
      have b : (W ++ T).length = n := by rw [List.length_append,← eq,h]
      generalize U ++ S = L at a ⊢
      generalize W ++ T = R at b ⊢
      match L,R with
      | [],[] =>
        exact ⟨[],.refl _,.refl _,by simp [Tied]⟩
      | x::L, y::R =>
        rw [List.length_cons] at a b
        have a' : L = [] := List.length_eq_zero.mp (by omega)
        have b' : R = [] := List.length_eq_zero.mp (by omega)
        subst L; subst R
        exact ⟨[(x,y)],.refl _,.refl _,by simp [Tied]⟩
      | [],_::_ | _::_,[] => simp at a b; omega
    have step {U' S' W' T' : List V} {x y : V} (l' : Stock U' S') (r' : Stock W' T')
        (a : (x::(U' ++ S')).Perm (U ++ S)) (b : (y::(W' ++ T')).Perm (W ++ T))
        (ok : x ∈ U' ∨ y ∈ W') (ro : U'.length + W'.length ≤ n) :
        ∃ E : List (V × V), (E.map Prod.fst).Perm (U ++ S) ∧
          (E.map Prod.snd).Perm (W ++ T) ∧ Tied E := by
      have ax := a.length_eq
      have bx := b.length_eq
      simp only [List.length_append,List.length_cons] at ax bx
      obtain ⟨E,he,hd,ht⟩ := ih (n-1) (by omega) l' r' (by omega) (by omega) (by omega)
      refine ⟨(x,y)::E,(he.cons x).trans a,(hd.cons y).trans b,tied_cons ht ?_⟩
      exact ok.imp (fun k => he.symm.subset (List.mem_append_left _ k))
        (fun k => hd.symm.subset (List.mem_append_left _ k))
    by_cases left : ∃ x ∈ U, x ∉ S
    · obtain ⟨x,hx,hs⟩ := left
      have := l.many (by omega) x hx hs
      have ne : T ≠ [] := by intro e; rw [e, List.length_nil] at eq; omega
      obtain ⟨y,T',rfl⟩ := List.exists_cons_of_ne_nil ne
      have p : (x::(U.erase x ++ S)).Perm (U ++ S) :=
        (List.perm_cons_erase hx).symm.append_right _
      exact step (l.leaf x hs) r.tail p List.perm_middle.symm
        (Or.inr (r.sub y (List.mem_cons_self _ _))) (by rw [List.length_erase_of_mem hx]; omega)
    by_cases right : ∃ y ∈ W, y ∉ T
    · obtain ⟨y,hy,ht⟩ := right
      have := r.many (by omega) y hy ht
      have ne : S ≠ [] := by intro e; rw [e, List.length_nil] at h room; omega
      obtain ⟨x,S',rfl⟩ := List.exists_cons_of_ne_nil ne
      have p : (y::(W.erase y ++ T)).Perm (W ++ T) :=
        (List.perm_cons_erase hy).symm.append_right _
      exact step l.tail (r.leaf y ht) List.perm_middle.symm p
        (Or.inl (l.sub x (List.mem_cons_self _ _))) (by rw [List.length_erase_of_mem hy]; omega)
    have bigL := l.full left
    have bigR := r.full right
    have neL : S ≠ [] := by intro e; rw [e,List.length_nil] at h bigL; omega
    have neR : T ≠ [] := by intro e; rw [e,List.length_nil] at eq bigR; omega
    obtain ⟨x,S',rfl⟩ := List.exists_cons_of_ne_nil neL
    obtain ⟨y,T',rfl⟩ := List.exists_cons_of_ne_nil neR
    exact step l.tail r.tail List.perm_middle.symm List.perm_middle.symm
      (Or.inl (l.sub x (List.mem_cons_self _ _))) (by omega)

end Flow
