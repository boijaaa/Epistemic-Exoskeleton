import EdgeCuts
namespace Multiply
variable {b m : Nat}
def allBits : (n : Nat) → List (Fin n → Bool)
| 0 => [fun x => Fin.elim0 x]
| n+1 => (allBits n).bind fun f =>
    [fun i => Fin.cases false f i,fun i => Fin.cases true f i]
theorem completeBits (g : Fin b → Bool) : g ∈ allBits b := by
  induction b with
  | zero =>
    have e : g = fun x => Fin.elim0 x := by funext i; exact Fin.elim0 i
    exact List.mem_singleton.mpr e
  | succ n ih =>
    rw [allBits]
    refine List.mem_bind.mpr ⟨fun i => g i.succ,ih _,?_⟩
    have e : g = fun i => Fin.cases (g 0) (fun j => g j.succ) i := by
      funext i;refine Fin.cases rfl (fun j => ?_) i;simp
    generalize h : g 0 = t at e
    cases t
    · exact List.mem_cons.mpr (.inl e)
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr e))

abbrev Group (b m : Nat) := Row b m × List (Fin b)
def expand (j : Fin m) (g : List (Group b m)) :=
  g.bind fun r => r.2.map fun y => (r.1,(j,y))
def penalty (u : Fin b → Bool) (a : Bool) : List (Fin b) → Nat
| [] => 0
| x::xs => delta a (u x) + penalty u a xs
def score (u : Fin b → Bool) : List (Group b m) → Nat
| [] => 0
| r::rs => min (penalty u false r.2) (penalty u true r.2) + score u rs
def slice (j : Fin m) (e : List (Edge (Row b m))) :=
  e.filter fun r => decide (r.2.1 = j)
theorem paySlice (j : Fin m) (u : Fin b → Bool) (f : Row b m → Bool)
    (e : List (Edge (Row b m))) :
    pay (layer j u f) (slice j e) = pay (layer j u f) e := by
  unfold slice
  induction e with
  | nil => rfl
  | cons a e ih =>
    by_cases q : a.2.1=j
    · simp [q,pay,ih]
    · rw [List.filter_cons,if_neg (by simp [q]),ih,pay];simp [layer,q]
theorem scoreBound (j : Fin m) (u : Fin b → Bool) (f : Row b m → Bool)
    (l : List (Row b m)) (g : List (Group b m))
    (e : (slice j (links l)).Perm (expand j g)) :
    score u g ≤ cost (layer j u f) l := by
  rw [← payPath,← paySlice,payPerm _ _ _ e]
  clear e
  induction g with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have add (xs : List (Fin b)) :
        pay (layer j u f) (List.map (fun y => (r.1,(j,y))) xs ++ expand j rs) =
          penalty u (f r.1) xs + pay (layer j u f) (expand j rs) := by
      induction xs with
      | nil => simp [penalty]
      | cons x xs q =>
        rw [List.map_cons,List.cons_append,pay,q,penalty]
        simp [layer,Nat.add_assoc]
    change _ ≤ pay _ (List.map (fun y => (r.1,(j,y))) r.2 ++ expand j rs)
    rw [score,add]
    apply Nat.add_le_add _ ih
    cases f r.1
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _

def mix (u : Fin b → Bool) := ∃ x y, u x ≠ u y
def Bounds (z : Fin m) (p : Fin b) (l : List (Row b m)) (k : Nat)
    (groups : Fin m → List (Group b m)) :=
  ∀ j, (slice j (links l)).Perm (expand j (groups j)) ∧
    ∀ u ∈ allBits b, mix u →
      (if j = z then ¬ Outside p u → 2*k ≤ score u (groups j)
       else 2*k+1 ≤ score u (groups j))

def predictions : List (Row b m) → List (Row b m → Bool)
| [] => [fun _ => false]
| a::l => (predictions l).bind fun f =>
    [fun x => if x=a then false else f x,fun x => if x=a then true else f x]
theorem predComplete (f : Row b m → Bool) (l : List (Row b m)) :
    ∃ g ∈ predictions l, ∀ x ∈ l, g x = f x := by
  induction l with
  | nil => exact ⟨fun _ => false,by simp [predictions],by simp⟩
  | cons a l ih =>
    obtain ⟨g,h,e⟩ := ih
    refine ⟨fun x => if x=a then f a else g x,?_,?_⟩
    · rw [predictions]; refine List.mem_bind.mpr ⟨g,h,?_⟩
      cases f a <;> simp
    · intro x q
      by_cases z : x=a
      · simp [z]
      · simp [z,e x ((List.mem_cons.mp q).resolve_left z)]

def fast {α : Type} (e : α → α → Nat) : List α → Nat × Nat
| [] => (0,0)
| [_] => (0,0)
| x::y::l =>
  let p := fast e (y::l)
  (max (e x y+p.2) p.1,p.1)
theorem fastEq {α : Type} (e : α → α → Nat) (l : List α) :
    fast e l = (matching e l,matching e l.tail) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l => rw [fast,ih,matching];rfl

theorem matchMono {α : Type} (e g : α → α → Nat) (l : List α)
    (h : ∀ a d, (a,d) ∈ links l → e a d ≤ g a d) :
    matching e l ≤ matching g l := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons x l =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons y l =>
      have s (a d) (v : (a,d) ∈ links (y::l)) : e a d ≤ g a d :=
        h _ _ (by rw [links]; exact List.mem_cons.mpr (.inr v))
      have t : e x y ≤ g x y := h _ _ (by rw [links]; simp)
      rw [matching,matching]
      have i := matchMono e g (y::l) s
      have j := matchMono e g l (by
        intro a d q
        cases l with
        | nil => simp [links] at q
        | cons b l => exact s _ _ (by rw [links];exact List.mem_cons.mpr (.inr q)))
      omega
termination_by l.length

def partialPrice (z j : Fin m) (p : Fin b) (L : List (Row b m))
    (g : Row b m → Bool) : Price b m :=
  fun a d => if a ∈ L ∧ (d.1 = z ∨ d.1 = j) then delta (g a) (decide (d.2=p)) else 0
def Rare (z : Fin m) (p : Fin b) (l : List (Row b m)) (k : Nat)
    (sel : Fin m → List (Row b m)) :=
  ∀ j, j ≠ z → ∀ g ∈ predictions (sel j),
    2*k < (fast (partialPrice z j p (sel j) g) l).1

theorem contrast (p : Fin b) (u : Fin b → Bool) (out : Outside p u) (h : mix u)
    (x : Fin b) (a : Bool) : delta (decide (a = u p)) (decide (x=p)) = delta a (u x) := by
  by_cases g : x=p
  · subst x; by_cases e : a=u p <;> simp [delta,e]
  have ne : u x ≠ u p := by
    intro q
    have e (i : Fin b) : u i = u p := by
      by_cases d : i=p
      · rw [d]
      · exact (out i x d g).trans q
    obtain ⟨i,j,n⟩ := h
    exact n ((e i).trans (e j).symm)
  cases a <;> cases t : u x <;> cases s : u p <;> simp_all [delta]

theorem matchRare (M : Machine b m) (z j : Fin m) (p : Fin b) (l : List (Row b m))
    (k : Nat) (sel : Fin m → List (Row b m)) (r : Rare z p l k sel)
    (leg : ∀ e ∈ links l, legal M e) (ne : j ≠ z)
    (u v : Fin b → Bool) (f g : Row b m → Bool)
    (a : Outside p u) (d : Outside p v) (hu : mix u) (hv : mix v) :
    2*k < matching (plus (layer z u f) (layer j v g)) l := by
  let pred (x : Row b m) := if rowOut M x=z then decide (f x=u p) else decide (g x=v p)
  obtain ⟨y,mem,eq⟩ := predComplete pred (sel j)
  have bnd := r j ne y mem
  rw [fastEq] at bnd
  refine Nat.lt_of_lt_of_le bnd (matchMono _ _ _ ?_)
  intro x t h
  have hx : rowOut M x=t.1 := leg (x,t) h
  unfold partialPrice
  split
  · rename_i s
    rw [eq x s.1]
    rcases s.2 with q|q
    · simp [pred,hx,q,plus,layer,Ne.symm ne,contrast p u a hu]
    · simp [pred,hx,q,plus,layer,ne,contrast p v d hv]
  · omega

theorem verifiedCuts (M : Machine b m) (z : Fin m) (p : Fin b) (l : List (Row b m)) (k : Nat)
    (groups : Fin m → List (Group b m)) (sel : Fin m → List (Row b m))
    (leg : ∀ e ∈ links l, legal M e)
    (ok : Bounds z p l k groups) (r : Rare z p l k sel) :
    CutTest p l k := by
  intro x y j h u v a d ne ux vx cond
  have hu : mix u := ⟨x,y,ux⟩
  have hv : mix v := ⟨x,y,vx⟩
  have i := (ok j).2 u (completeBits u) hu
  have t := (ok h).2 v (completeBits v) hv
  have si := scoreBound _ u a l _ (ok j).1
  have st := scoreBound _ v d l _ (ok h).1
  by_cases jz : j=z
  · subst j
    rw [if_pos rfl] at i
    rw [if_neg (Ne.symm ne)] at t
    rcases cond with ⟨a1,b1⟩|⟨a1,b1⟩
    · have q := i (fun g => ux (g x y a1 b1))
      left;rw [costPlus];omega
    · right;exact matchRare M z h p l k sel r leg (Ne.symm ne) u v a d a1 b1 hu hv
  rw [if_neg jz] at i
  by_cases hz : h=z
  · subst h
    rw [if_pos rfl] at t
    rcases cond with ⟨a1,b1⟩|⟨a1,b1⟩
    · have q := t (fun g => vx (g x y a1 b1))
      left;rw [costPlus];omega
    · right
      have eq : plus (layer j u a) (layer z v d) = plus (layer z v d) (layer j u a) := by
        funext x y; exact Nat.add_comm _ _
      rw [eq]
      exact matchRare M z j p l k sel r leg jz v u d a b1 a1 hv hu
  rw [if_neg hz] at t
  left;rw [costPlus];omega

theorem legalPath (M : Machine b m) (l : List (Row b m)) (h : Path M l) :
    ∀ e ∈ links l, legal M e := by
  induction l with
  | nil => simp [links]
  | cons x l ih =>
    cases l with
    | nil => simp [links]
    | cons y l =>
      intro e mem
      rw [links,List.mem_cons] at mem
      rcases mem with rfl|q
      · exact h.1
      · exact ih h.2 e q
#print axioms verifiedCuts
