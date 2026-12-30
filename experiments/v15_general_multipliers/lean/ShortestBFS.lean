import ProductGraph

/-! §9. Executable breadth-first shortest-length algorithm for every b,m ≥ 2.
The graph stores only the actual state and the states of candidates that
have not yet made a different prediction. -/

namespace ShortestBFS
open Multiplication ProductGraph

section Search
variable {V Q : Type} (step : V → Q → V) (alphabet : List Q) (goal : V → Bool)

/-- The same vertex may appear several times in a layer. This does not
affect the first accepting layer. No ordering on functions is required. -/
def walk : V → List Q → V
  | x,[] => x
  | x,p::w => walk (step x p) w

theorem walk_append (x : V) (u v : List Q) :
    walk step x (u ++ v) = walk step (walk step x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Search at most n layers forward from L. Sentinel n+1 means failure. -/
def seek : Nat → List V → Nat
  | 0,L => if L.any goal then 0 else 1
  | n+1,L => if L.any goal then 0 else 1 + seek n (expand step alphabet L)

def Hit (L : List V) (n : Nat) : Prop :=
  ∃ x ∈ L, ∃ w, w.length = n ∧ goal (walk step x w) = true

theorem hit_zero (L : List V) : Hit step goal L 0 ↔ L.any goal = true := by
  simp [Hit,walk,List.any_eq_true]

theorem hit_succ (full : ∀ d, d ∈ alphabet) (L : List V) (n : Nat) :
    Hit step goal L (n+1) ↔ Hit step goal (expand step alphabet L) n := by
  constructor
  · rintro ⟨x,hx,w,hn,h⟩
    cases w with
    | nil => simp at hn
    | cons p w =>
      rw [List.length_cons] at hn
      exact ⟨_,in_expand.mpr ⟨x,hx,p,full _,rfl⟩,w,Nat.succ.inj hn,h⟩
  · rintro ⟨y,hy,w,hn,h⟩
    obtain ⟨x,hx,p,_,rfl⟩ := in_expand.mp hy
    exact ⟨x,hx,p::w,by rw [List.length_cons,hn],h⟩

theorem seek_first (full : ∀ d, d ∈ alphabet) {L : List V} {n fuel : Nat}
    (ok : Hit step goal L n) (low : ∀ t, Hit step goal L t → n ≤ t) (room : n ≤ fuel) :
    seek step alphabet goal fuel L = n := by
  induction n generalizing L fuel with
  | zero =>
    have := (hit_zero step goal L).mp ok
    cases fuel <;> simp [seek,this]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      have miss : L.any goal ≠ true := by
        intro a
        have := low _ ((hit_zero step goal L).mpr a)
        omega
      have next := (hit_succ step alphabet goal full L n).mp ok
      have best : ∀ t, Hit step goal (expand step alphabet L) t → n ≤ t := by
        intro t ht
        have := low _ ((hit_succ step alphabet goal full L t).mpr ht)
        omega
      rw [seek,if_neg miss,ih next best (by omega),Nat.add_comm]

end Search

section Rivals
variable {m b : Nat} (A : Model m b) (o : Fin m) (zero : Fin b)

abbrev Rival (m b : Nat) := Model m b × Fin m
abbrev State (m b : Nat) := Fin m × List (Rival m b)

/-- Initially discard all machines that agree with A on every word. -/
def initial : State m b :=
  (o,((candidates m b (o,zero)).filter (fun M => !(equivalent A M o))).map (fun M => (M,o)))

def compareAt (s : Fin m) (p : Fin b) (v : Rival m b) : Option (Rival m b) :=
  if v.1.out v.2 p = A.out s p then some (v.1,v.1.next v.2 p) else none

def advance (x : State m b) (p : Fin b) : State m b :=
  (A.next x.1 p,x.2.filterMap (compareAt A x.1 p))

def accepted (x : State m b) := x.2.isEmpty

/-- No candidate is dropped without an output discrepancy. -/
def Tracks (w : List (Fin b)) (x : State m b) : Prop :=
  x.1 = run A o w ∧ ∀ M s, (M,s) ∈ x.2 ↔
    (¬ ∀ v, answer M o v = answer A o v) ∧
    answer M o w = answer A o w ∧ s = run M o w

theorem initial_tracks : Tracks A o [] (initial A o zero) := by
  refine ⟨rfl,?_⟩
  intro M s
  change (M,s) ∈ List.map _ _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨P,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨?_,rfl,rfl⟩
    intro a
    have := (List.mem_filter.mp h).2
    simp [(equivalent_iff A P o).mpr a] at this
  · rintro ⟨ne,_,rfl⟩
    exact ⟨M,List.mem_filter.mpr ⟨candidates_all _ _,by rw [Bool.not_eq_true',Bool.eq_false_iff]; exact fun e => ne ((equivalent_iff _ _ _).mp e)⟩,rfl⟩

theorem step_tracks {w : List (Fin b)} {x : State m b} (h : Tracks A o w x) (p : Fin b) :
    Tracks A o (w ++ [p]) (advance A x p) := by
  rw [Tracks,advance]
  refine ⟨by rw [run_append]; dsimp only; rw [h.1]; rfl,?_⟩
  intro M s
  dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨P,i⟩,live,e⟩
    unfold compareAt at e
    split at e
    · next out =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨ne,agree,eq⟩ := (h.2 P i).mp live
      subst i
      rw [h.1] at out
      refine ⟨ne,?_,by rw [run_append]; rfl⟩
      rw [answer_append,answer_append,agree]
      exact congrArg (List.append _) (congrArg (fun d => [d]) out)
    · contradiction
  · rintro ⟨ne,ok,rfl⟩
    have out := out_at ok (v := []) rfl
    rw [answer_append,answer_append] at ok
    have eq := (List.append_inj ok (by simp [answer_length])).1
    refine ⟨(M,run M o w),(h.2 _ _).mpr ⟨ne,eq,rfl⟩,?_⟩
    rw [compareAt,h.1,run_append]
    exact if_pos out

theorem walk_tracks (w : List (Fin b)) :
    Tracks A o w (walk (advance A) (initial A o zero) w) := by
  rw [← List.reverse_reverse w]
  generalize w.reverse = v
  induction v with
  | nil => exact initial_tracks _ _ _
  | cons p v ih =>
    rw [List.reverse_cons,walk_append]
    exact step_tracks A o ih p

theorem accepted_iff (w : List (Fin b)) :
    accepted (walk (advance A) (initial A o zero) w) = true ↔ EnoughByAnswer A o w := by
  have t := walk_tracks A o zero w
  rw [accepted,List.isEmpty_iff]
  constructor
  · intro empty M agree
    apply Classical.byContradiction
    intro ne
    have e := (t.2 M (run M o w)).mpr ⟨ne,agree,rfl⟩
    rw [empty] at e
    contradiction
  · intro ok
    apply Classical.byContradiction
    intro h
    obtain ⟨⟨M,s⟩,live⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨ne,same,_⟩ := (t.2 M s).mp live
    exact ne (ok M same)

end Rivals

section Finite
variable {m b : Nat}

/-- Each candidate contributes at most m+1 choices: one state, or deletion. -/
def choices : List (Model m b) → List (List (Rival m b))
  | [] => [[]]
  | M::C =>
    let R := choices C
    R ++ (digits m).bind (fun s => R.map (fun L => (M,s)::L))

theorem choices_length (C : List (Model m b)) :
    (choices C).length = (m+1)^C.length := by
  induction C with
  | nil => simp [choices]
  | cons M C ih =>
    rw [choices,List.length_append,bind_length (digits m)
      (fun s => (choices C).map (fun L => (M,s)::L)) (choices C).length
      (fun _ _ => List.length_map _ _),digits_length,List.length_cons,Nat.pow_succ,ih,
      Nat.mul_succ,Nat.mul_comm m,Nat.add_comm]

theorem start_choices (A : Model m b) (o : Fin m) (C : List (Model m b)) :
    ((C.filter (fun M => !(equivalent A M o))).map (fun M => (M,o))) ∈ choices C := by
  induction C with
  | nil => exact List.mem_cons_self _ _
  | cons M C ih =>
    rw [choices,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_bind.mpr ⟨o,mem_digits _ _,List.mem_map_of_mem _ ih⟩)
    · exact List.mem_append_left _ ih

theorem next_choices (A : Model m b) (s : Fin m) (p : Fin b)
    {C : List (Model m b)} {L : List (Rival m b)} (h : L ∈ choices C) :
    L.filterMap (compareAt A s p) ∈ choices C := by
  induction C generalizing L with
  | nil =>
    simp [choices] at h
    subst L
    exact List.mem_cons_self _ _
  | cons M C ih =>
    rw [choices] at h ⊢
    rcases List.mem_append.mp h with old | live
    · exact List.mem_append_left _ (ih old)
    · obtain ⟨r,_,hr⟩ := List.mem_bind.mp live
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      rw [List.filterMap_cons,compareAt]
      by_cases e : M.out r p = A.out s p
      · rw [if_pos e]
        exact List.mem_append_right _ (List.mem_bind.mpr
          ⟨M.next r p,mem_digits _ _,List.mem_map_of_mem _ (ih ht)⟩)
      · rw [if_neg e]
        exact List.mem_append_left _ (ih ht)

/-- An explicit finite covering set of graph vertices. The solver below
never constructs this product. -/
theorem graph_size (A : Model m b) (o : Fin m) (zero : Fin b) :
    ∃ V : List (State m b), V.length = m * (m+1)^((m*b)^(m*b)) ∧
      initial A o zero ∈ V ∧ ∀ x ∈ V, ∀ p, advance A x p ∈ V := by
  let C := candidates m b (o,zero)
  refine ⟨product (digits m) (choices C),?_,?_,?_⟩
  · rw [product_length,digits_length,choices_length,candidates_length]
  · exact mem_product.mpr ⟨mem_digits _ _,start_choices A o C⟩
  · intro x hx p
    exact mem_product.mpr ⟨mem_digits _ _,next_choices A _ p (mem_product.mp hx).2⟩

end Finite

section Shortest
variable {m b : Nat}

/-- Compute the first accepting layer, using any independently given bound. -/
def distance (A : Model m b) (o : Fin m) (zero : Fin b) (fuel : Nat) :=
  seek (advance A) (digits b) accepted fuel [initial A o zero]

theorem distance_eq (A : Model m b) (o : Fin m) (zero : Fin b) {n fuel : Nat}
    (h : Shortest (EnoughByAnswer A o) n) (bounded : n ≤ fuel) :
    distance A o zero fuel = n := by
  apply seek_first _ _ _ (mem_digits b) _ _ bounded
  · obtain ⟨w,e,q⟩ := h.2
    exact ⟨_,List.mem_cons_self _ _,w,e,(accepted_iff _ _ _ _).mpr q⟩
  · rintro t ⟨x,hx,w,rfl,hg⟩
    have : x = initial A o zero := by simpa using hx
    subst x
    exact h.1 _ ((accepted_iff _ _ _ _).mp hg)

/-- k may be the least integer with b^k ≥ m. The formula bound is a fuel
limit only. The output is the exact minimum, even for multi-digit m. -/
def boundedLength (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) :=
  distance (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩ ⟨0,by omega⟩
    (m*b*(3*k+1)+2*k)

theorem bounded_correct (hb : 2 ≤ b) (hm : 2 ≤ m) {k : Nat} (hk : m ≤ b^k) :
    Shortest (EnoughByAnswer (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩)
      (boundedLength hb hm k) := by
  obtain ⟨n,h,_,bound⟩ := Arbitrary.arbitrary_bounds hb hm
  unfold boundedLength
  rw [distance_eq _ _ _ h (bound k hk)]
  exact h

/-- A total executable answer for all b,m ≥ 2, including m > b. -/
def exactLength (b m : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) := boundedLength hb hm m

theorem exact_correct (b m : Nat) (hb : 2 ≤ b) (hm : 2 ≤ m) :
    Shortest (EnoughByAnswer (Arbitrary.mulMachine b m (by omega)) ⟨0,by omega⟩)
      (exactLength b m hb hm) :=
  bounded_correct hb hm (Nat.le_of_lt (Arbitrary.wide_enough hb m))

end Shortest

/- Concrete completeness test. The entire finite computation for base two,
    multiplier two is checked by the kernel as well. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem binary_twice :
    Shortest (EnoughByAnswer (Arbitrary.mulMachine 2 2 (by decide)) ⟨0,by decide⟩) 6 := by
  have e : exactLength 2 2 (by decide) (by decide) = 6 := by decide
  exact e ▸ exact_correct 2 2 (by decide) (by decide)

#print axioms binary_twice
#print axioms graph_size
#print axioms accepted_iff
#print axioms seek_first
#print axioms distance_eq
#print axioms bounded_correct
#print axioms exact_correct
end ShortestBFS
