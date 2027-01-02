import Standard
import Instance
namespace Multiply
variable {b m : Nat}
abbrev Edges (b m : Nat) := List (Edge (Row b m))
def disjointPrice (E : Edges b m) (e : Price b m) :=
  ∀ x y z, (x,y) ∈ E → (y,z) ∈ E → e x y = 0 ∨ e y z = 0
def selection (E : Edges b m) (p : Price b m) (n : Nat) :=
  ∃ e, disjointPrice E e ∧ (∀ a d, (a,d) ∈ E → e a d ≤ p a d) ∧ n ≤ pay e E
theorem selectBound {E : Edges b m} {p : Price b m} {n : Nat}
    (h : selection E p n) (l : List (Row b m)) (eq : (links l).Perm E) :
    n ≤ matching p l := by
  obtain ⟨e,dis,le,c⟩ := h
  rw [← payPerm e _ _ eq,payPath] at c
  exact Nat.le_trans c (matchThin e p l
    (fun x y z a d => dis x y z (eq.mem_iff.mp a) (eq.mem_iff.mp d))
    (fun x y a => le _ _ (eq.mem_iff.mp a)))
-- The first link of a reserved prefix can pay one extra unit.
def EdgeBound (E : Edges b m) (p : Price b m) (k : Nat) (x o : Row b m) :=
  4*k < pay p E ∨ selection E p (2*k+1) ∨
  (1 ≤ p x o ∧ ∃ e, disjointPrice E e ∧ (∀ a d, (a,d) ∈ E → e a d ≤ p a d) ∧
    2*k ≤ pay e E ∧ e x o = 0 ∧ ∀ v, (o,v) ∈ E → e o v = 0)
theorem edgeBound_sound (E : Edges b m) (p : Price b m) (k : Nat)
    (x o : Row b m) (l : List (Row b m))
    (h : EdgeBound E p k x o) (eq : (links (x::o::l)).Perm E) :
    4*k < cost p (x::o::l) ∨ 2*k < matching p (x::o::l) := by
  rcases h with a|a|⟨a,e,di,le,t,q,u⟩
  · left;rw [← payPath,payPerm _ _ _ eq];exact a
  · right;exact selectBound a _ eq
  right
  have s (i j) (z : (i,j) ∈ links l) : (i,j) ∈ E := by
    apply eq.mem_iff.mp
    cases l with
    | nil => simp [links] at z
    | cons v l => rw [links,links];exact .tail _ (.tail _ z)
  have bound := matchThin e p l (fun i j a c d => di _ _ _ (s _ _ c) (s _ _ d))
    (fun i j c => le _ _ (s _ _ c))
  have z : cost e (o::l) = cost e l := by
    cases l with
    | nil => rfl
    | cons y l =>
      have v := u y (eq.mem_iff.mp (by rw [links,links];simp))
      rw [cost,v,Nat.zero_add]
  rw [← payPerm _ _ _ eq,payPath,cost,q,z] at t
  rw [matching];omega

def StrongCuts (E : Edges b m) (z : Fin m) (p : Fin b) (k : Nat)
    (x o : Row b m) :=
  (∀ (j : Fin m) (u : Fin b → Bool) (f : Row b m → Bool), mix u →
    if j=z then ¬Outside p u → 2*k ≤ pay (layer j u f) E
    else 2*k+1 ≤ pay (layer j u f) E) ∧
  (∀ (j : Fin m) (u v : Fin b → Bool) (a d : Row b m → Bool), j ≠ z →
    Outside p u → Outside p v → mix u → mix v →
    EdgeBound E (plus (layer z u a) (layer j v d)) k x o)

theorem cutBridge {E : Edges b m} {z : Fin m} {p : Fin b} {k : Nat}
    {x o : Row b m} {l : List (Row b m)}
    (h : StrongCuts E z p k x o) (pm : (links (x::o::l)).Perm E) :
    CutTest p (x::o::l) k := by
  intro i d j t u v f g ne ui vi cond
  have hu : mix u := ⟨i,d,ui⟩
  have hv : mix v := ⟨i,d,vi⟩
  have a := h.1 j u f hu
  have bnd := h.1 t v g hv
  rw [← payPerm _ _ _ pm,payPath] at a bnd
  by_cases jz : j=z
  · subst j
    rw [if_pos rfl] at a
    rw [if_neg (Ne.symm ne)] at bnd
    rcases cond with ⟨a1,b1⟩|⟨a1,b1⟩
    · have q := a (fun g => ui (g i d a1 b1))
      left;rw [costPlus];omega
    · exact edgeBound_sound _ _ _ _ _ _ (h.2 t u v f g (Ne.symm ne) a1 b1 hu hv) pm
  rw [if_neg jz] at a
  by_cases tz : t=z
  · subst t
    rw [if_pos rfl] at bnd
    rcases cond with ⟨a1,b1⟩|⟨a1,b1⟩
    · have q := bnd (fun g => vi (g i d a1 b1))
      left;rw [costPlus];omega
    · have eq : plus (layer j u f) (layer z v g) = plus (layer z v g) (layer j u f) := by
        funext i d; exact Nat.add_comm _ _
      rw [eq]
      exact edgeBound_sound _ _ _ _ _ _ (h.2 j v u g f jz b1 a1 hv hu) pm
  rw [if_neg tz] at bnd
  left;rw [costPlus];omega
#print axioms cutBridge

def keeps (M : Machine b m) (a : Row b m) :=
  ∀ i, a.1 < i → M.step a.1 a.2 < M.step i a.2
theorem frontOfList {M : Machine b m} (w : List (Row b m)) (l : List (Row b m))
    (nl : l ≠ []) (h : ∀ a ∈ w, keeps M a) :
    Front M (w.length+1) (w++l) := by
  induction w with
  | nil => cases l <;> simp_all [Front]
  | cons x w ih =>
    exact ⟨h x (by simp),ih (fun i g => h i (by simp [g]))⟩

theorem endsApp {α : Type} (x : α) (l : List α) : ends x (l++[x]) := by
  induction l with
  | nil => rfl
  | cons y l ih => cases l <;> exact ih

theorem countPerm {l d : List (Row b m)} (h : l.Perm d) (a : Row b m) :
    l.count a = d.count a := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.count_cons,ih]
  | swap => simp only [List.count_cons]; omega
  | trans _ _ i j => exact i.trans j

structure Layout (M : Machine b m) (z : Fin m) (k : Nat) where
  start : Row b m
  second : Row b m
  tip : Row b m
  final : Row b m
  rest : Edges b m
  graph : Edges b m
  rank : Row b m → Nat
  beginAt : start.1=z
  distinct : start ≠ final
  more : graph ≠ []
  trail : Trail start ((start,second)::rest) tip
  size : rest.length+2=2*k
  holds : ∀ a ∈ vertices ((start,second)::rest) tip, keeps M a
  balance : balanced ((final,tip)::graph)
  connected : leads ((final,tip)::graph) tip rank
  valid : ∀ a ∈ ((start,second)::rest) ++ graph, legal M a
  degree : ∀ a, (vertices (((start,second)::rest)++graph) final).count a = 2*k+1
  localRows : Local M final (((start,second)::rest)++graph)
  cuts : StrongCuts (((start,second)::rest)++graph) z start.2 k start second

theorem layoutExact (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (k : Nat)
    (D : Layout (machine hb hm) ⟨0,by omega⟩ k) : Exact b m k hb hm := by
  let pre := (D.start,D.second)::D.rest
  refine realize hb hm lt k D.start D.tip D.final (by rw [D.beginAt]) D.start.2 pre D.graph D.rank
    D.trail D.balance D.connected D.valid D.degree ?_
  intro l pl path
  let r := vertices (pre++l) D.final
  have pm : (pre++l).Perm (pre++D.graph) := pl.append_left _
  have link : links r = pre++l := (linked _ _ _ (Recipe.path_append D.trail path)).1
  have linkPerm : (links r).Perm (pre++D.graph) := by rw [link];exact pm
  have cnt (a) : r.count a=2*k+1 :=
    (countPerm ((pm.map Prod.fst).append_right [D.final]) a).trans (D.degree a)
  have start : ∃ xs, r=D.start::D.second::xs := by
    have path' : Trail D.second (D.rest++l) D.final :=
      (show Trail D.start ((D.start,D.second)::(D.rest++l)) D.final from
        Recipe.path_append D.trail path).2
    obtain ⟨xs,eq⟩ := (linked _ _ _ path').2
    exact ⟨xs,congrArg (List.cons D.start) eq⟩
  have fin : ends D.final r := endsApp _ _
  have loc : Local (machine hb hm) D.final (links r) := by
    obtain ⟨f,g,y,h,ny,t⟩ := D.localRows
    exact ⟨fun a ha mem => f a ha (linkPerm.mem_iff.mp mem),
      fun a mem => ⟨(g a (linkPerm.mem_iff.mp mem)).1,fun q =>
        (g a (linkPerm.mem_iff.mp mem)).2 (linkPerm.mem_iff.mp q)⟩,
      y,linkPerm.mem_iff.mpr h,ny,t⟩
  have front : Front (machine hb hm) (2*k+1) r := by
    obtain ⟨xs,e⟩ := (linked _ _ _ path).2
    have nl : xs ≠ [] := by
      intro u;subst xs
      have q := congrArg List.length e
      simp [vertices] at q
      have l0 := pl.length_eq
      exact D.more (List.length_eq_zero.mp (by simp [q] at l0;omega))
    have eq : r = vertices pre D.tip ++ xs := by
      unfold r vertices
      rw [List.map_append,List.append_assoc]
      change _ ++ vertices l D.final = _
      rw [e,List.append_assoc];rfl
    have sz : (vertices pre D.tip).length=2*k := by
      simp [vertices,pre];exact D.size
    rw [eq,← sz]
    exact frontOfList _ _ nl D.holds
  obtain ⟨xs,u⟩ := start
  change CutTest _ r k ∧ _ ∧ Pack _ r _
  refine ⟨?_,front,?_⟩
  · rw [u] at linkPerm ⊢
    exact cutBridge D.cuts linkPerm
  · rw [u] at loc fin cnt ⊢
    exact localPack _ _ _ D.distinct _ fin _ cnt loc
#print axioms layoutExact
