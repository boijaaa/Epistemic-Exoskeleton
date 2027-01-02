import Plan
import Exists
namespace Multiply
variable {V : Type} [DecidableEq V]
def Weak (E : List (Edge V)) := ∀ C : V → Prop,
  (∀ e ∈ E, C e.1 ↔ C e.2) → ∀ x y, C x → C y

omit [DecidableEq V] in
theorem flow (E : List (Edge V)) (C : V → Prop) [DecidablePred C]
    (rev : ∀ e ∈ E, C e.2 → C e.1) :
    ((E.map Prod.snd).filter (fun v => decide (C v))).length ≤
      ((E.map Prod.fst).filter (fun v => decide (C v))).length ∧
    (((E.map Prod.snd).filter (fun v => decide (C v))).length =
      ((E.map Prod.fst).filter (fun v => decide (C v))).length →
      ∀ e ∈ E, C e.1 → C e.2) := by
  induction E with
  | nil => simp
  | cons a E ih =>
    have t := rev a (by simp)
    obtain ⟨p,q⟩ := ih (fun e h => rev e (by simp [h]))
    simp only [List.map_cons,List.filter_cons,decide_eq_true_eq]
    by_cases f : C a.2
    · simp only [if_pos f,if_pos (t f),List.length_cons]
      refine ⟨by omega,?_⟩
      intro h e g
      rcases List.mem_cons.mp g with rfl|i
      · exact fun _ => f
      · exact q (by omega) e i
    by_cases d : C a.1
    · simp only [if_neg f,if_pos d,List.length_cons]; constructor <;> omega
    · simp only [if_neg f,if_neg d]
      refine ⟨p,?_⟩
      intro h e g
      rcases List.mem_cons.mp g with rfl|i
      · exact fun u => False.elim (d u)
      · exact q h e i

omit [DecidableEq V] in
theorem leastN (P : Nat → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,u⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases t : ∃ i, i<n ∧ P i
    · obtain ⟨i,lt,e⟩ := t
      exact ih i lt e
    exact ⟨n,u,fun m p => Nat.le_of_not_gt fun a => t ⟨m,a,p⟩⟩

inductive Back (E : List (Edge V)) (o : V) : V → Nat → Prop
| stop : Back E o o 0
| cons {x y n} : (x,y) ∈ E → Back E o y n → Back E o x (n+1)

theorem rankExists (E : List (Edge V)) (bal : balanced E) (conn : Weak E) (o : V) :
    ∃ rank, leads E o rank := by
  let C := fun x => ∃ n, Back E o x n
  letI : DecidablePred C := fun x => Classical.propDecidable _
  have dir (e : Edge V) (h : e ∈ E) (v : C e.2) : C e.1 := by
    obtain ⟨n,u⟩ := v
    exact ⟨_,Back.cons h u⟩
  have pm : (E.map Prod.fst).Perm (E.map Prod.snd) := List.perm_iff_count.mpr bal
  have opposite := (flow E C dir).2 (pm.filter (fun v => decide (C v))).length_eq.symm
  have all (x) : C x := conn C (fun e h => ⟨opposite e h,dir e h⟩) o x ⟨0,.stop⟩
  have best (x) := leastN (fun n => Back E o x n) (all x)
  let r := fun x => Classical.choose (best x)
  have hr (x) : Back E o x (r x) ∧ ∀ n, Back E o x n → r x ≤ n :=
    Classical.choose_spec (best x)
  refine ⟨r,?_⟩
  intro a _ ne
  obtain ⟨x,y⟩ := a
  change x ≠ o at ne
  have z := (hr x).1
  generalize q : r x = n at z
  cases z with
  | stop => contradiction
  | @cons _ w j mem path =>
    have v := (hr w).2 j path
    exact ⟨(x,w),mem,rfl,by change r w < j+1;omega⟩
#print axioms rankExists

theorem balanceOpen (pre E : List (Edge V)) (s t f : V) (h : Trail s pre t)
    (deg : ∀ v, ((pre++E).map Prod.fst).count v + (if f=v then 1 else 0) =
      ((pre++E).map Prod.snd).count v + (if s=v then 1 else 0)) :
    balanced ((f,t)::E) := by
  intro v
  have d := deg v
  have z := Recipe.path_count h v
  simp only [List.map_cons,List.count_cons,beq_iff_eq,List.map_append,List.count_append] at d ⊢
  omega

variable {b m : Nat}
def LayerConn (E : Edges b m) := ∀ C : Row b m → Prop,
  (∀ e ∈ E, C e.1 ↔ C e.2) → ∀ j x y, C (j,x) ↔ C (j,y)
theorem weakLayers (hb : 2 ≤ b) (hm : 2 ≤ m) (lt : m < b)
    (E : Edges b m) (s t : Row b m)
    (nonempty : ∀ a, ∃ d, (a,d) ∈ E)
    (valid : ∀ e ∈ E, legal (machine hb hm) e)
    (connected : LayerConn E) : Weak ((s,t)::E) := by
  intro C inv x y h
  have f (e) (mem : e ∈ E) := inv e (List.mem_cons.mpr (Or.inr mem))
  have g := connected C f
  obtain ⟨a,e⟩ := oneReach hb hm lt x.1 y.1
  obtain ⟨d,mem⟩ := nonempty (x.1,a)
  have v : (machine hb hm).step x.1 a = d.1 := valid _ mem
  have dx : C d := (f _ mem).mp ((g _ x.2 a).mp h)
  have eq := v.symm.trans e
  have out := (g d.1 d.2 y.2).mp dx
  rw [eq] at out; exact out
#print axioms weakLayers
