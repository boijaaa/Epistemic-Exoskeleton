import Majority
import IsoCheck
namespace Multiply.ExactTest
variable {b m : Nat}

def pairs (M : Machine b m) (D : Step b m) : Fin m → Fin m → List (Fin b) → List (Fin m × Fin m)
| s,t,[] => [(s,t)]
| s,t,x::xs => (s,t) :: pairs M D (M.step s x) (D t x) xs

def uniform (M : Machine b m) (z : Fin m) (w : List (Fin b)) (r : Nat) :=
  ∀ c x, r ≤ (trace M z w).count (c,x)

def splitPath (M : Machine b m) (D : Step b m) (z : Fin m) (w : List (Fin b)) :=
  ∃ c u v, (c,u) ∈ pairs M D z z w ∧ (c,v) ∈ pairs M D z z w ∧ u≠v

theorem startPair (M : Machine b m) (D : Step b m) (s t : Fin m) (w : List (Fin b)) :
    (s,t) ∈ pairs M D s t w := by
  cases w <;> simp [pairs]

theorem edgePair (M : Machine b m) (D : Step b m) (s t c : Fin m) (x : Fin b)
    (w : List (Fin b)) (h : (c,x) ∈ trace M s w) :
    ∃ u, (c,u) ∈ pairs M D s t w ∧ (M.step c x,D u x) ∈ pairs M D s t w := by
  induction w generalizing s t with
  | nil => simp [trace] at h
  | cons a w ih =>
    rw [trace,List.mem_cons] at h
    rw [pairs]
    rcases h with q|q
    · cases q
      exact ⟨t,by simp,List.mem_cons.mpr (.inr (startPair _ _ _ _ _))⟩
    · obtain ⟨u,h1,h2⟩ := ih _ (D t a) q
      exact ⟨u,List.mem_cons.mpr (.inr h1),List.mem_cons.mpr (.inr h2)⟩

def follows (M : Machine b m) (D : Step b m) (z : Fin m) (g : Fin m → Fin m) :=
  g z=z ∧ ∀ c x, D (g c) x = g (M.step c x)

theorem noSplitMap (hb : 2 ≤ b) (M : Machine b m) (D : Step b m) (z : Fin m)
    (w : List (Fin b)) (k : Nat) (vis : uniform M z w (2*k+1)) (h : ¬splitPath M D z w) :
    ∃ g, follows M D z g := by
  have every (c x) := edgePair M D z z c x w
    (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by omega : 0<2*k+1) (vis c x)))
  have each (c) : ∃ u, (c,u) ∈ pairs M D z z w := by
    obtain ⟨u,l,_⟩ := every c ⟨0,by omega⟩
    exact ⟨u,l⟩
  let g := fun c => Classical.choose (each c)
  have unique (c u) (p : (c,u) ∈ pairs M D z z w) : g c=u :=
    Classical.byContradiction fun e => h ⟨c,_,_,Classical.choose_spec (each c),p,e⟩
  refine ⟨g,unique z z (startPair _ _ _ _ _),?_⟩
  intro c x
  obtain ⟨u,l,p⟩ := every c x
  rw [unique c u l,unique _ _ p]

theorem equalNoSplit (hb : 2 ≤ b) (hm : 2 ≤ m) (N : Machine b m) (z : Fin m)
    (h : alike (machine hb hm) N z z) (w : List (Fin b)) :
    ¬splitPath (machine hb hm) N.step z w := by
  let M := machine hb hm
  let f := decode hb hm (probeLength b m) N
  have p : preserves M N z f := decode_preserves hb hm _ (probe_bound hb m) N z h
  have agree (c u t) (v : List (Fin b)) (e : (c,u) ∈ pairs M N.step (f t) t v) : f u = c := by
    induction v generalizing t with
    | nil => simp [pairs] at e;rw [e.1,e.2]
    | cons a v ih =>
      rw [pairs,List.mem_cons] at e
      rcases e with e|e
      · cases e; rfl
      · rw [←(p.2 t a).2] at e
        exact ih _ e
  rintro ⟨c,u,v,a,d,ne⟩
  have q (t) (e : (c,t) ∈ pairs M N.step z z w) : f t = c :=
    agree c t z w (by rwa [p.1])
  exact ne ((bijective hb hm N z f p).2 u v ((q u a).trans (q v d).symm))

theorem linkedCost (M N : Machine b m) (z : Fin m) (g : Fin m → Fin m)
    (h : follows M N.step z g) (c : Fin m) (x : Fin b)
    (bad : N.out (g c) x ≠ M.out c x) (w : List (Fin b)) (s : Fin m) :
    (trace M s w).count (c,x) ≤ gap M N s (g s) w := by
  induction w generalizing s with
  | nil => simp [trace]
  | cons a w ih =>
    have e : gap M N s (g s) (a::w) =
      gap M N (M.step s a) (N.step (g s) a) w + if N.out (g s) a=M.out s a then 0 else 1 := rfl
    rw [e,h.2,trace,List.count_cons]
    apply Nat.add_le_add (ih _)
    by_cases eq : (s,a) = (c,x)
    · cases eq; simp [bad]
    · simp [eq]

theorem linkedAlike (M N : Machine b m) (z : Fin m) (g : Fin m → Fin m)
    (h : follows M N.step z g) (w : List (Fin b)) (k : Nat) (vis : uniform M z w (2*k+1))
    (near : gap M N z z w ≤ 2*k) : alike M N z z := by
  have out (c x) : N.out (g c) x = M.out c x := by
    apply Classical.byContradiction;intro bad
    have v := linkedCost M N z g h c x bad w z
    rw [h.1] at v
    have := vis c x
    omega
  have eq (s : Fin m) (v : List (Fin b)) : run N (g s) v = run M s v := by
    induction v generalizing s with
    | nil => rfl
    | cons a v ih => rw [run,run.eq_2 M,out,h.2,ih]
  intro v
  simpa only [h.1] using eq z v

def initial (hm : 2 ≤ m) : Fin m := ⟨0,by omega⟩

/-- One purely structural obstruction. It mentions neither candidate output
    tables nor observed answers, and uses only the path along the given input. -/
def obstruction (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b)) :=
  ∃ D, splitPath (machine hb hm) D (initial hm) w ∧
       cost hb (machine hb hm) D (initial hm) w ≤ 2*k

theorem criterion (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b)) :
    robust (machine hb hm) (initial hm) w k ↔
    uniform (machine hb hm) (initial hm) w (2*k+1) ∧ ¬obstruction hb hm k w := by
  let M := machine hb hm
  let z := initial hm
  constructor
  · intro h
    refine ⟨wideFreq hb hm w k h,?_⟩
    rintro ⟨D,spl,c⟩
    let N : Machine b m := ⟨mode hb M D z w,D⟩
    exact equalNoSplit hb hm N z ((ball M z w k).mp h N c) w spl
  · rintro ⟨vis,no⟩
    apply (ball M z w k).mpr
    intro N near
    have nonsplit : ¬splitPath M N.step z w := by
      intro s
      exact no ⟨N.step,s,Nat.le_trans (cost_le hb M N.step z w N.out) near⟩
    obtain ⟨g,hg⟩ := noSplitMap hb M N.step z w k vis nonsplit
    exact linkedAlike M N z g hg w k vis near

#print axioms criterion
end Multiply.ExactTest
