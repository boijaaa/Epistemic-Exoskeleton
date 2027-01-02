import Arbitrary

/-! §9. Finite detection of two inequivalent machines.
This file contains executable enumeration and reachability routines,
with the cardinality bounds proved via lists. -/

namespace ProductGraph
open Multiplication

section Enumeration
variable {V W : Type} [DecidableEq V]

/-- Every function on a finite set, encoded by independently choosing a
value for each key. The fallback is irrelevant when all keys are present. -/
def tables (vals : List W) (z : W) : List V → List (V → W)
  | [] => [fun _ => z]
  | k::keys => vals.bind fun w =>
      (tables vals z keys).map (fun t i => if i = k then w else t i)

omit [DecidableEq V] in
theorem bind_length (L : List V) (f : V → List W) (k : Nat)
    (h : ∀ v ∈ L, (f v).length = k) :
    (L.bind f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons v L ih =>
    change (f v ++ L.bind f).length = _
    rw [List.length_append,h _ (List.mem_cons_self _ _),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem tables_length (vals : List W) (z : W) (keys : List V) :
    (tables vals z keys).length = vals.length ^ keys.length := by
  induction keys with
  | nil => simp [tables]
  | cons k ks ih =>
    rw [tables,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact bind_length _ _ _ (fun _ _ => by rw [List.length_map,ih])

theorem tables_all {vals : List W} (full : ∀ w, w ∈ vals) (z : W)
    (t : V → W) {keys : List V} (all : ∀ i, i ∈ keys) :
    t ∈ tables vals z keys := by
  have on : ∀ l : List V, ∃ g ∈ tables vals z l, ∀ i ∈ l, g i = t i := by
    intro l
    induction l with
    | nil => exact ⟨_,List.mem_cons_self _ _,by simp⟩
    | cons k l ih =>
      obtain ⟨g,hg,agree⟩ := ih
      refine ⟨_,List.mem_bind.mpr ⟨t k,full _,List.mem_map_of_mem _ hg⟩,?_⟩
      intro i hi
      change (if i = k then t k else g i) = t i
      split
      · next e => rw [e]
      · next ne => exact agree i ((List.mem_cons.mp hi).resolve_left ne)
  obtain ⟨g,hg,agree⟩ := on keys
  rwa [← show g = t from funext fun i => agree i (all _)]

variable {m b : Nat}

abbrev Model (m b : Nat) := Machine (Fin m) (Fin b) (Fin b)

def cells (m b : Nat) := product (digits m) (digits b)

theorem cells_all (m b : Nat) (x : Fin m × Fin b) : x ∈ cells m b :=
  mem_product.mpr ⟨mem_digits _ _,mem_digits _ _⟩

theorem cells_length (m b : Nat) : (cells m b).length = m*b := by
  rw [cells,product_length,digits_length,digits_length]

def decode (t : Fin m × Fin b → Fin m × Fin b) : Model m b :=
  ⟨fun r p => (t (r,p)).1,fun r p => (t (r,p)).2⟩

def candidates (m b : Nat) (z : Fin m × Fin b) : List (Model m b) :=
  (tables (cells m b) z (cells m b)).map decode

theorem candidates_length (m b : Nat) (z : Fin m × Fin b) :
    (candidates m b z).length = (m*b)^(m*b) := by
  rw [candidates,List.length_map,tables_length,cells_length]

theorem candidates_all (z : Fin m × Fin b) (M : Model m b) : M ∈ candidates m b z := by
  let t := fun x : Fin m × Fin b => (M.next x.1 x.2,M.out x.1 x.2)
  exact List.mem_map.mpr ⟨t,tables_all (cells_all m b) z t (cells_all m b),rfl⟩

end Enumeration

section Closure
variable {V Q : Type} [DecidableEq V]

/-- One deterministic transition for each symbol. -/
def expand (step : V → Q → V) (alphabet : List Q) (L : List V) :=
  L.bind fun x => alphabet.map (step x)

omit [DecidableEq V] in
theorem in_expand {step : V → Q → V} {alphabet : List Q} {L : List V} {y : V} :
    y ∈ expand step alphabet L ↔ ∃ x ∈ L, ∃ p ∈ alphabet, step x p = y := by
  simp [expand,List.mem_bind]

variable (step : V → Q → V) (alphabet : List Q) (vertices : List V) (o : V)

/-- Keep exactly one copy of each state in the accumulated reachable set
when the vertices is duplicate-free. -/
def reach : Nat → List V
  | 0 => [o]
  | n+1 =>
    let R := reach n
    let L := R ++ expand step alphabet R
    vertices.filter (fun x => decide (x ∈ L))

variable {step alphabet vertices o}

theorem reach_step (all : ∀ x, x ∈ vertices) (n : Nat) (x : V) :
    x ∈ reach step alphabet vertices o (n+1) ↔
    x ∈ reach step alphabet vertices o n ∨
      ∃ y ∈ reach step alphabet vertices o n, ∃ p ∈ alphabet, step y p = x := by
  rw [reach,List.mem_filter]
  simp only [all,true_and,decide_eq_true_eq,List.mem_append,in_expand]

theorem reach_nd (nd : vertices.Nodup) (n : Nat) :
    (reach step alphabet vertices o n).Nodup := by
  cases n with
  | zero => simp [reach]
  | succ n =>
    rw [reach]
    exact nd.sublist (List.filter_sublist _)

theorem in_reach (all : ∀ x, x ∈ vertices) (n : Nat) :
    o ∈ reach step alphabet vertices o n := by
  induction n with
  | zero => simp [reach]
  | succ n ih => exact (reach_step all _ _).mpr (.inl ih)

theorem reach_closed (all : ∀ x, x ∈ vertices) (nd : vertices.Nodup) :
    ∀ x ∈ reach step alphabet vertices o vertices.length, ∀ p ∈ alphabet,
      step x p ∈ reach step alphabet vertices o vertices.length := by
  let L := reach step alphabet vertices o
  have strong : ∀ n, (∀ x ∈ L n, ∀ p ∈ alphabet, step x p ∈ L n) ∨
      n+1 ≤ (L n).length := by
    intro n
    induction n with
    | zero => right; simp [L,reach]
    | succ n ih =>
      have sub : ∀ x ∈ L n, x ∈ L (n+1) :=
        fun x hx => (reach_step all n x).mpr (.inl hx)
      by_cases h : ∀ x ∈ L (n+1), x ∈ L n
      · left
        intro x hx p hp
        exact (reach_step all _ _).mpr (.inr ⟨x,h _ hx,p,hp,rfl⟩)
      · have inc : ∃ x ∈ L (n+1), x ∉ L n :=
          Classical.byContradiction fun no => h fun x hx =>
            Classical.byContradiction fun ne => no ⟨x,hx,ne⟩
        obtain ⟨x,hx,abs⟩ := inc
        rcases ih with old | size
        · rcases (reach_step all n x).mp hx with e | ⟨y,hy,p,hp,e⟩
          · exact (abs e).elim
          · exact (abs (e ▸ old y hy p hp)).elim
        · have len := length_le_of_subset (x::L n) (L (n+1))
            (List.nodup_cons.mpr ⟨abs,reach_nd nd n⟩) (by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | h'
              · exact hx
              · exact sub _ h')
          rw [List.length_cons] at len
          right
          omega
  have cap := length_le_of_subset (L vertices.length) vertices (reach_nd nd _) (fun x _ => all _)
  exact (strong _).resolve_right (by omega)

theorem reach_sound (all : ∀ x, x ∈ vertices)
    (P : V → Prop) (start : P o) (closed : ∀ x, P x → ∀ p ∈ alphabet, P (step x p)) :
    ∀ n, ∀ x ∈ reach step alphabet vertices o n, P x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = o := by simpa [reach] using hx
    exact this ▸ start
  | succ n ih =>
    intro x hx
    rcases (reach_step all _ x).mp hx with old | ⟨v,hv,p,hp,rfl⟩
    · exact ih x old
    · exact closed _ (ih _ hv) _ hp

end Closure

section Comparison
variable {m b : Nat} (A M : Model m b) (o : Fin m)

def parallel (x : Fin m × Fin m) (p : Fin b) := (A.next x.1 p,M.next x.2 p)

/-- A single product graph has m² vertices. There is no bound on the
length of subsequent questions in the specification of equivalence. -/
def equivalent : Bool :=
  let R := reach (parallel A M) (digits b) (cells m m) (o,o) (m*m)
  R.all fun x => (digits b).all fun p => decide (M.out x.2 p = A.out x.1 p)

theorem equivalent_iff :
    equivalent A M o = true ↔ ∀ v, answer M o v = answer A o v := by
  let R := reach (parallel A M) (digits b) (cells m m) (o,o) (m*m)
  constructor
  · intro h
    have step : ∀ x ∈ R, ∀ p, parallel A M x p ∈ R := by
      have next := reach_closed (step := parallel A M) (alphabet := digits b) (o := (o,o))
        (cells_all m m) (product_nodup (digits_nodup m) (digits_nodup m))
      rw [cells_length] at next
      exact fun x hx p => next x hx _ (mem_digits _ p)
    have out : ∀ x ∈ R, ∀ p, M.out x.2 p = A.out x.1 p := by
      intro x hx p
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp h x hx) p (mem_digits _ _))
    have eq : ∀ v, ∀ x ∈ R, answer M x.2 v = answer A x.1 v := by
      intro v
      induction v with
      | nil => intro _ _; rfl
      | cons p v ih =>
        intro x hx
        rw [answer_cons,answer_cons,out _ hx]
        exact congrArg (List.cons _) (ih _ (step _ hx p))
    exact fun v => eq v (o,o) (in_reach (cells_all _ _) _)
  · intro h
    have sound : ∀ x ∈ R, ∃ w, x = (run A o w,run M o w) := by
      refine reach_sound (cells_all _ _) (fun x => ∃ w, x = (run A o w,run M o w)) ⟨[],rfl⟩ ?_ _
      rintro x ⟨w,rfl⟩ p _
      exact ⟨w ++ [p],by rw [run_append,run_append]; rfl⟩
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨w,rfl⟩ := sound _ hx
    apply List.all_eq_true.mpr
    intro p _
    exact decide_eq_true (out_at (h (w ++ [p])) (v := []) rfl)

end Comparison

#print axioms candidates_length
#print axioms candidates_all
#print axioms reach_closed
#print axioms equivalent_iff
end ProductGraph
