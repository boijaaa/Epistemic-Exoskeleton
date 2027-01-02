import Fast
import Plan
namespace Multiply
variable {b m : Nat} {α : Type}
theorem matchJoin (e : α → α → Nat) (l r : List α) :
    matching e l + matching e r ≤ matching e (l++r) := by
  match l with
  | [] => simp [matching]
  | [x] =>
    cases r with
    | nil => simp [matching]
    | cons y ys => simp [matching];omega
  | x::y::xs =>
    have h := matchJoin e (y::xs) r
    have g := matchJoin e xs r
    rw [matching,List.cons_append,List.cons_append,matching]
    rw [List.cons_append] at h
    omega
termination_by l.length

theorem splitEdges (l r : List α) (x : α) :
    links (l++x::r) = links (l++[x]) ++ links (x::r) := by
  induction l with
  | nil => simp [links]
  | cons a l ih =>
    cases l with
    | nil => simp [links]
    | cons y ys =>
      simp only [List.cons_append,links] at ih ⊢
      exact congrArg (List.cons (a,y)) ih
theorem endSplit (F : α) (l : List α) (h : ends F l) : ∃ v, l=v++[F] := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    cases l with
    | nil => exact ⟨[],by change x=F at h;rw [h];rfl⟩
    | cons y r =>
      obtain ⟨v,e⟩ := ih h
      exact ⟨x::v,congrArg (List.cons x) e⟩

def beginWith [DecidableEq α] (x : α) : List α → Bool
| [] => false
| a::_ => decide (a=x)
theorem startSplit [DecidableEq α] (x : α) (l : List α) (h : beginWith x l = true) :
    ∃ v, l=x::v := by
  cases l with
  | nil => contradiction
  | cons a l => simp [beginWith] at h;exact ⟨l,by rw [h]⟩
def loopEdges (P F : α) (X Y : List α) := links (X++[P]) ++ links (F::Y)
theorem splice [DecidableEq α] (P F : α) (X Y L : List α)
    (s : beginWith P L = true) (t : ends F L) :
    (links (X++(L++Y))).Perm (loopEdges P F X Y ++ links L) := by
  have l : links (X++(L++Y)) = links (X++[P]) ++ links (L++Y) := by
    obtain ⟨v,rfl⟩ := startSplit _ _ s
    exact splitEdges X (v++Y) P
  have r : links (L++Y) = links L ++ links (F::Y) := by
    obtain ⟨v,rfl⟩ := endSplit F L t
    rw [List.append_assoc, List.singleton_append,splitEdges]
  rw [l,r,loopEdges,List.append_assoc]
  exact List.perm_append_comm.append_left _
theorem payAppend (p : Price b m) (l r : Edges b m) : pay p (l++r) = pay p l + pay p r := by
  induction l with
  | nil => simp [pay]
  | cons a l ih => rw [List.cons_append,pay,ih,pay.eq_2 p a l,Nat.add_assoc]

theorem readTrace (M : Machine b m) (P : Row b m) (l : List (Row b m))
    (s : beginWith P l = true) (h : ∀ e ∈ links l, legal M e) :
    trace M P.1 (l.map Prod.snd) = l := by
  obtain ⟨v,rfl⟩ := startSplit _ _ s
  clear s
  induction v generalizing P with
  | nil => simp [trace]
  | cons a v ih =>
    rw [links] at h
    have q : M.step P.1 P.2 = a.1 := h (P,a) (by simp)
    rw [List.map_cons,trace,q,ih a (fun e mem => h e (.tail _ mem))]

theorem prependFront (M : Machine b m) (n : Nat) (X L : List (Row b m))
    (hn : 0<n) (p : ∀ a ∈ X, keeps M a) (h : Front M n L) :
    Front M (X.length+n) (X++L) := by
  induction X with
  | nil => simpa
  | cons x X ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append]
    have ht := ih (fun a v => p a (.tail _ v))
    have z : 0<X.length+n := by omega
    generalize X.length+n=i at ht z ⊢
    cases i with
    | zero => omega
    | succ i => exact ⟨p x (by simp),ht⟩
theorem extendFront (M : Machine b m) (n : Nat) (L Y : List (Row b m))
    (h : Front M n L) : Front M n (L++Y) := by
  induction L generalizing n with
  | nil => cases n <;> simp_all [Front]
  | cons x L ih =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | n+2 => exact ⟨h.1,ih _ h.2⟩
