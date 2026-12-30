import FlowCirculation
import ShortestBFS

/-! Finite decision procedure for §2. This exhaustive reference implementation
uses the integral-flow reduction, not a list of candidate input words.
It does not use the Python min-cost implementation. -/

namespace FlowSearch
open Flow Multiplication ProductGraph

section Finite
variable {V K : Type}

def allIn (L : List V) (all : ∀ t, t ∈ L) (p : V → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ x ∈ L, p x) ⟨fun h x => h x (all x),fun h x _ => h x⟩

def someIn (L : List V) (all : ∀ t, t ∈ L) (p : V → Prop) [DecidablePred p] :
    Decidable (∃ x, p x) :=
  decidable_of_iff (∃ x ∈ L, p x) ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,all x,h⟩⟩

def lists (L : List V) : Nat → List (List V)
  | 0 => [[]]
  | n+1 => L.bind (fun v => (lists L n).map (List.cons v))

theorem lists_iff {L : List V} (full : ∀ x, x ∈ L) {n : Nat} {w : List V} :
    w ∈ lists L n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [lists]
  | succ n ih =>
    rw [lists,List.mem_bind]
    constructor
    · rintro ⟨x,_,hx⟩
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      rw [List.length_cons,ih.mp hu]
    · intro len
      cases w with
      | nil => simp at len
      | cons x u =>
        rw [List.length_cons] at len
        exact ⟨x,full _,List.mem_map_of_mem _ (ih.mpr (Nat.succ.inj len))⟩

variable [DecidableEq V]

def Cuts (D : List V) (A : V) (N : List (V × V)) :=
  ∀ P : V → Prop, (∀ e ∈ N, P e.1 ↔ P e.2) → P A → ∀ k ∈ D, P k

def cutsDec (L : List V) (all : ∀ t, t ∈ L)
    (D : List V) (A : V) (N : List (V × V)) : Decidable (Cuts D A N) :=
  decidable_of_iff
    (∀ F ∈ tables [false,true] false L,
      (∀ e ∈ N, F e.1 = true ↔ F e.2 = true) → F A = true → ∀ k ∈ D, F k = true)
    (by
      constructor
      · intro h P closed pa
        letI : DecidablePred P := fun x => Classical.propDecidable _
        let F := fun t => decide (P t)
        have mem : F ∈ tables [false,true] false L :=
          tables_all (by intro t; cases t <;> simp) _ _ all
        have got := h F mem (by simpa [F] using closed) (by simpa [F] using pa)
        simpa [F] using got
      · exact fun h F _ => h (fun x => F x = true))

/-- Feasibility is invariant under reordering the list of groups and
under reordering the occurrence list N. -/
theorem replace {L D R : List V} {f : V → V} {row next : V → K}
    {A Z : V} {N M Q : List (V × V)} (h : Network L D f row next A Z N Q)
    (eq : ∀ x, x ∈ D ↔ x ∈ R) (p : N.Perm M) :
    Network L R f row next A Z M Q := by
  refine ⟨(eq A).mp h.first,(eq Z).mp h.last,fun e he => (eq _).mp (h.targets _ (p.symm.subset he)),
    fun e he => p.subset (h.support _ he),h.quota.trans (p.map _),h.capacity,?_,?_⟩
  · have u := p.append_right Q
    exact ((u.symm.map Prod.fst).cons Z).trans (h.balance.trans ((u.map Prod.snd).cons A))
  · intro P c a x hx
    exact h.connected P (fun i hi => c _ (p.subset hi)) a _ ((eq x).mpr hx)

end Finite

section Decisions
variable {m b : Nat}

local instance allScenes (p : Scene b m → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  allIn (cells m b) (cells_all m b) p

def namesDec (o : Fin m) (f : Scene b m → Scene b m) (p : Fin b) : Decidable (Names f p) :=
  allIn (tables (tables (digits m) o (digits m)) (fun _ => o) (digits b))
    (fun σ => tables_all (fun t => tables_all (mem_digits m) _ t (mem_digits m))
      _ σ (mem_digits b))
    (fun σ => (∀ r, σ p r = r) → (∀ q r t, σ q r = σ q t → r = t) →
      (∀ x : Scene b m, σ x.2 x.1 = σ (f x).2 (f x).1) → ∀ q r, σ q r = r)

local instance groupsDec (f : Scene b m → Scene b m) (R : List (Scene b m)) :
    Decidable (Groups f R) :=
  decidable_of_iff
    (R.Nodup ∧ (∀ k ∈ R, f k = k) ∧ (∀ x, f x ∈ R) ∧ (∀ x, (f x).1 = x.1))
    ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

local instance networkDec (L D : List (Scene b m)) (f : Scene b m → Scene b m)
    (row next : Scene b m → Fin m) (A Z : Scene b m) (N Q : List (Scene b m × Scene b m)) :
    Decidable (Network L D f row next A Z N Q) :=
  letI := cutsDec _ (cells_all m b) D A N
  decidable_of_iff
    (A ∈ D ∧ Z ∈ D ∧ (∀ e ∈ N, e.2 ∈ D) ∧ (∀ e ∈ Q, e ∈ N) ∧
      (L.map (fun x => (f x,next x))).Perm (N.map (fun e => (e.1,row e.2))) ∧
      (∀ k : Scene b m, @List.count _ instBEqOfDecidableEq k (L.map f) ≤
        @List.count _ instBEqOfDecidableEq k (Q.map Prod.snd) + 1) ∧
      (Z::(N ++ Q).map Prod.fst).Perm (A::(N ++ Q).map Prod.snd) ∧ Cuts D A N)
    ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩


/-- All finite choices. u and v store only digit coordinates, since source
and destination rows are fixed. The support of N gives H automatically. -/
def Schedule (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) : Prop :=
  let o : Fin m := ⟨0,by omega⟩
  let zero : Fin b := ⟨0,by omega⟩
  let next := Circuit.nxt (times b m o.isLt hb)
  let L := Recipe.scenes b m o.isLt hb
  let tags := tables (digits b) zero L
  ∃ u ∈ tags,
    let f := fun x : Scene b m => (x.1,u x)
    let R := L.filter (fun x => decide (f x = x))
    Groups f R ∧ Names f zero ∧
    ∃ v ∈ tags,
      let edge := fun x => (f x,(next x,v x))
      let N := L.map edge
      ∃ A ∈ R, A.1 = o ∧ ∃ Z ∈ R, ∃ S ∈ lists L q,
        Network L R f Prod.fst next A Z N (S.map edge)

def scheduleDec (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) : Decidable (Schedule hm hb q) := by
  letI inst : ∀ (f : Scene b m → Scene b m) (p : Fin b), Decidable (Names f p) :=
    namesDec ⟨0,by omega⟩
  unfold Schedule
  dsimp only
  infer_instance

theorem schedule_iff (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) :
    Schedule hm hb q ↔ Feasible hm hb q := by
  let o : Fin m := ⟨0,by omega⟩
  let zero : Fin b := ⟨0,by omega⟩
  let next := Circuit.nxt (times b m o.isLt hb)
  let L := Recipe.scenes b m o.isLt hb
  let tags := tables (digits b) zero L
  have all := Recipe.scenes_all b m o.isLt hb
  have nd := Recipe.scenes_nodup b m o.isLt hb
  constructor
  · rintro ⟨u,_,group,names,v,_,A,_,start,Z,_,S,mem,net⟩
    exact ⟨_,_,_,_,_,_,group,names,start,net,by rw [List.length_map]; exact (lists_iff all).mp mem⟩
  · rintro ⟨f,R,A,Z,N,Q,part,names,start,net,cost⟩
    obtain ⟨g,S,_,law,normal,extra⟩ := net.assign_scenes nd all
    let u := fun x => (f x).2
    let v := fun x => (g x).2
    have uf : (fun x : Scene b m => (x.1,u x)) = f :=
      funext (fun x => Prod.ext (part.same x).symm rfl)
    have vg : (fun x : Scene b m => (next x,v x)) = g :=
      funext (fun x => Prod.ext (law x).symm rfl)
    have table : ∀ t : Scene b m → Fin b, t ∈ tags :=
      fun t => tables_all (mem_digits _) _ t all
    let R' := L.filter (fun x => decide (f x = x))
    have eq : ∀ x, x ∈ R ↔ x ∈ R' := by
      intro x
      simp only [R',List.mem_filter,decide_eq_true_eq]
      exact ⟨fun h => ⟨all _,part.fixed x h⟩,fun ⟨_,h⟩ => h ▸ part.mem x⟩
    have group : Groups f R' :=
      ⟨nd.sublist (List.filter_sublist _),fun x hx => part.fixed _ ((eq _).mpr hx),
        fun x => (eq _).mp (part.mem x),part.same⟩
    have count := congrArg List.length extra
    rw [List.length_map,cost] at count
    have mem : S ∈ lists L q := (lists_iff all).mpr count
    refine ⟨u,table _,?_⟩
    rw [uf]
    refine ⟨group,names,v,table _,A,(eq _).mp net.first,start,Z,(eq _).mp net.last,
      S,mem,?_⟩
    have e : (fun x => (f x,(next x,v x))) = (fun x => (f x,g x)) :=
      funext (fun x => Prod.ext rfl (congrFun vg x))
    change Network L R' f Prod.fst next A Z (L.map (fun x => (f x,(next x,v x))))
      (S.map (fun x => (f x,(next x,v x))))
    rw [e,extra]
    exact replace net eq normal.symm

/-- Check feasibility at a prescribed extra cost. -/
def test (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) : Bool :=
  @decide (Schedule hm hb q) (scheduleDec hm hb q)

theorem test_iff (hm : 2 ≤ m) (hb : m ≤ b) (q : Nat) :
    test hm hb q = true ↔ Feasible hm hb q := by
  letI := scheduleDec hm hb q
  unfold test
  rw [decide_eq_true_eq,schedule_iff]

end Decisions

def first (p : Nat → Bool) : Nat → Nat → Nat
  | 0,r => r
  | n+1,r => if p r then r else first p n (r+1)

theorem first_at (p : Nat → Bool) (q : Nat) (hit : p q = true)
    (lower : ∀ t, p t = true → q ≤ t) {n r : Nat} (lo : r ≤ q) (hi : q ≤ r+n) :
    first p n r = q := by
  induction n generalizing r with
  | zero => rw [first]; omega
  | succ n ih =>
    rw [first]
    split
    · next h => have := lower _ h; omega
    · next h =>
      have ne : r ≠ q := by intro e; exact h (e.symm ▸ hit)
      exact ih (by omega) (by omega)

/-- The last value is a valid fallback by the independent upper bound. -/
def exactLength {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) :=
  1 + m*b + first (test hm hb) (m*b-m) 0

theorem exact_correct {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) :
    Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) (exactLength hm hb) := by
  obtain ⟨q,h,cap,low,eq⟩ := minimum hm hb
  have p := first_at (test hm hb) q ((test_iff hm hb q).mpr h)
    (fun t ht => low _ ((test_iff hm hb _).mp ht)) (n := m*b-m) (Nat.zero_le _) (by omega)
  rw [exactLength,p]
  exact eq

/-- The integer-flow algorithm and the independent simultaneous-machine
search compute the same number on their entire common domain. -/
theorem agrees_with_bfs {b m : Nat} (hm : 2 ≤ m) (hb : m ≤ b) :
    exactLength hm hb = ShortestBFS.exactLength b m (by omega) hm := by
  have f := exact_correct hm hb
  have g := ShortestBFS.exact_correct b m (by omega) hm
  rw [Arbitrary.same_as_times _ (by omega : 0 < m) hb] at g
  obtain ⟨x,hx,fx⟩ := f.2
  obtain ⟨y,hy,gy⟩ := g.2
  have := f.1 _ gy
  have := g.1 _ fx
  omega

#print axioms schedule_iff
#print axioms test_iff
#print axioms exact_correct
#print axioms agrees_with_bfs
end FlowSearch
