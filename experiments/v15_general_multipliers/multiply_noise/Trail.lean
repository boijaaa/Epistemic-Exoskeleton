import Euler
import Structural
namespace Multiply
abbrev Edge (α : Type) := α × α
abbrev Trail {α : Type} := @Recipe.Path (Edge α) α Prod.fst Prod.snd
variable {α : Type} [DecidableEq α]
def balanced (w : List (Edge α)) := ∀ a, (w.map Prod.fst).count a = (w.map Prod.snd).count a
def leads (w : List (Edge α)) (x : α) (rank : α → Nat) :=
  ∀ a ∈ w, a.1 ≠ x → ∃ d ∈ w, d.1 = a.1 ∧ rank d.2 < rank a.1
theorem openEuler (A : List (Edge α)) (x y : α) (rank : α → Nat)
    (bal : balanced ((y,x)::A)) (down : leads ((y,x)::A) x rank) :
    ∃ L, L.Perm A ∧ Trail x L y := by
  obtain ⟨L,p,h⟩ := Recipe.euler (src:=Prod.fst) (dst:=Prod.snd) ((y,x)::A) bal x rank down
  have e : (y,x) ∈ L := p.mem_iff.mpr (by simp)
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp e
  obtain ⟨z,u,v⟩ := Recipe.path_split h
  rw [Recipe.Path] at v
  have eq : y = z := v.1
  subst z
  refine ⟨r++l,?_,Recipe.path_append v.2 u⟩
  exact List.perm_append_comm.trans (List.perm_middle.symm.trans p).cons_inv

def vertices (l : List (Edge α)) (y : α) := l.map Prod.fst ++ [y]
def links : List α → List (Edge α)
| [] => []
| [_] => []
| x::y::xs => (x,y)::links (y::xs)
omit [DecidableEq α] in
theorem linked (x y : α) (l : List (Edge α)) (h : Trail x l y) :
    links (vertices l y) = l ∧ ∃ z, vertices l y = x::z := by
  induction l generalizing x with
  | nil => exact ⟨rfl,[],by change x = y at h; simp [vertices,h]⟩
  | cons a l ih =>
    obtain ⟨u,v⟩ := (show a.1 = x ∧ Trail a.2 l y from h)
    subst x
    obtain ⟨e,z,q⟩ := ih _ v
    change links (a.1 :: vertices l y) = a::l ∧ _
    rw [q] at e ⊢
    exact ⟨by rw [links,e],vertices l y,rfl⟩

variable {b m : Nat}
def legal (M : Machine b m) (a : Edge (Row b m)) := rowOut M a.1 = a.2.1
theorem replay (M : Machine b m) (x y : Row b m) (l : List (Edge (Row b m)))
    (h : Trail x l y) (ok : ∀ a ∈ l, legal M a) :
    trace M x.1 ((vertices l y).map Prod.snd) = vertices l y := by
  induction l generalizing x with
  | nil =>
    change x = y at h; subst x; simp [vertices,trace]
  | cons a l ih =>
    obtain ⟨u,v⟩ := (show a.1 = x ∧ Trail a.2 l y from h)
    subst x
    have f : M.step a.1.1 a.1.2 = a.2.1 := ok a (by simp)
    have z := ih _ v (fun d hd => ok d (by simp [hd]))
    change trace M _ ((a.1::vertices l y).map Prod.snd) = a.1::vertices l y
    rw [List.map_cons,trace,f,z]

theorem realize (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b) (k : Nat)
    (x o y : Row b m) (start : x.1.val = 0) (p : Fin b)
    (pre A : List (Edge (Row b m))) (rank : Row b m → Nat)
    (h : Trail x pre o) (bal : balanced ((y,o)::A)) (down : leads ((y,o)::A) o rank)
    (ok : ∀ a ∈ pre ++ A, legal (machine hb hm) a)
    (freq : ∀ a, (vertices (pre++A) y).count a = 2*k+1)
    (cert : ∀ l, l.Perm A → Trail o l y →
      let r := vertices (pre++l) y
      CutTest p r k ∧ Front (machine hb hm) (2*k+1) r ∧ Pack (machine hb hm) r (2*k+1)) :
    (∃ w : List (Fin b), w.length = (2*k+1)*b*m ∧ robust (machine hb hm) ⟨0,by omega⟩ w k) ∧
    (∀ w, robust (machine hb hm) ⟨0,by omega⟩ w k → (2*k+1)*b*m ≤ w.length) := by
  obtain ⟨l,pl,t⟩ := openEuler A o y rank bal down
  let r := vertices (pre++l) y
  let w := r.map Prod.snd
  have pp : (pre++l).Perm (pre++A) := pl.append_left _
  have pv : r.Perm (vertices (pre++A) y) := (pp.map Prod.fst).append_right _
  have tr : trace (machine hb hm) ⟨0,by omega⟩ w = r := by
    rw [show (⟨0,by omega⟩ : Fin m) = x.1 from Fin.ext start.symm]
    exact replay _ x y _ (Recipe.path_append h t) (fun a ha => ok a (pp.mem_iff.mp ha))
  have cp {u v : List (Row b m)} (a : Row b m) (e : u.Perm v) : u.count a = v.count a := by
    induction e with
    | nil => rfl
    | cons _ _ ih => simp only [List.count_cons,ih]
    | swap => simp only [List.count_cons]; omega
    | trans _ _ i j => exact i.trans j
  have cnt (a) : r.count a = 2*k+1 := (cp a pv).trans (freq a)
  have const (n v : Nat) : total n (fun _ => v) = n*v := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,Nat.succ_mul,Nat.add_comm]
  have sz := mass (machine hb hm) w ⟨0,by omega⟩
  rw [tr] at sz
  simp only [cnt,const] at sz
  have size : w.length = (2*k+1)*b*m := by
    rw [← sz];simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  obtain ⟨cc,ff,pk⟩ := cert l pl t
  refine ⟨⟨w,size,?_⟩,fun v e => lower hb hm lt v k e⟩
  apply upper hb hm lt w k _ p
  · intro a; rw [tr,cnt];exact Nat.le_refl _
  · rw [tr]; exact cc
  · apply one_of_pack _ _ rfl _ _ (separate hb hm lt)
    · rw [tr]; exact ff
    · rw [tr]; exact pk
#print axioms realize
