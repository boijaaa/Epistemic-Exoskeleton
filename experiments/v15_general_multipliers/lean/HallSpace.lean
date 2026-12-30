import HallCount
/-! 有限個の順列を一様に数えるための列挙。 -/
namespace Coverage
open Multiplication
open scoped Classical
noncomputable section
variable {α β : Type}

def bij (D : α → α) := (∀ i j, D i = D j → i = j) ∧ ∀ p, ∃ i, D i = p
def flipAt (D : α → α) (i j k : α) := if k=i then D j else if k=j then D i else D k
theorem flip_i (D : α → α) (i j : α) : flipAt D i j i = D j := if_pos rfl
theorem flip_j (D : α → α) (i j : α) : flipAt D i j j = D i := by
  by_cases e : j=i <;> simp [flipAt,e]
theorem flip_rest {i j k : α} (D : α → α) (h : k ≠ i) (h' : k ≠ j) :
    flipAt D i j k = D k := by simp [flipAt,h,h']
theorem flip_invol (i j : α) (D : α → α) : flipAt (flipAt D i j) i j = D := by
  funext k
  by_cases hi : k=i
  · subst k;rw [flip_i,flip_j]
  by_cases hj : k=j
  · subst k;rw [flip_j,flip_i]
  rw [flip_rest _ hi hj,flip_rest _ hi hj]
theorem flip_bij {D : α → α} (h : bij D) (i j : α) : bij (flipAt D i j) := by
  let w := flipAt id i j
  have invol : ∀ k, w (w k) = k := by
    intro k;by_cases hi : k=i
    · subst k;exact (congrArg w (flip_i id i j)).trans (flip_j id i j)
    by_cases hj : k=j
    · subst k;exact (congrArg w (flip_j id i j)).trans (flip_i id i j)
    exact (congrArg w (flip_rest id hi hj)).trans (flip_rest id hi hj)
  have hD : ∀ k, flipAt D i j k = D (w k) := by
    intro k;unfold w flipAt; split <;> first | rfl | split <;> rfl
  constructor
  · intro a b he; rw [hD,hD] at he
    exact (invol a).symm.trans ((congrArg w (h.1 _ _ he)).trans (invol b))
  · intro p;obtain ⟨k,hk⟩ := h.2 p;exact ⟨w k,by rw [hD,invol,hk]⟩

def maps (k : List β) (z : β) : List α → List (α → β)
  | [] => [fun _ => z]
  | a :: l => k.bind fun b => (maps k z l).map fun f x => if x=a then b else f x

theorem maps_mem (k : List β) (z : β) (full : ∀ b, b ∈ k) (l : List α) (D : α → β) :
    ∃ E ∈ maps k z l, ∀ a ∈ l, E a = D a := by
  induction l with
  | nil => exact ⟨fun _ => z, by simp [maps],by simp⟩
  | cons a l ih =>
    obtain ⟨f,hf,h⟩ := ih
    refine ⟨fun x => if x=a then D a else f x,?_,?_⟩
    · exact List.mem_bind.mpr ⟨D a,full _,List.mem_map.mpr ⟨f,hf,rfl⟩⟩
    · intro x hx;simp only [];by_cases e : x=a
      · subst x;rw [if_pos rfl]
      · rw [if_neg e,h _ ((List.mem_cons.mp hx).resolve_left e)]

theorem powers (l : List α) (all : ∀ a, a ∈ l) :
    ∃ C : List (α → Prop), C.length = 2^l.length ∧ ∀ p, p ∈ C := by
  let K : List Prop := [True,False]
  refine ⟨maps K False l,?_,?_⟩
  · clear all;induction l with
    | nil => rfl
    | cons a l ih =>
      rw [maps,List.length_cons,Nat.pow_succ]
      unfold K at *; simp only [List.bind_cons,List.bind_nil,List.length_append,List.length_map,ih,List.length_nil];omega
  · intro p
    have h : ∀ b : Prop, b ∈ K := by intro b;by_cases hb : b <;> simp [K,hb]
    obtain ⟨q,hq,h⟩ := maps_mem K False h l p
    rw [← show q=p from funext (fun a => h _ (all a))]
    exact hq

private theorem trim (l : List β) : ∃ k : List β, k.Nodup ∧ ∀ x, x ∈ k ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨k,nd,h⟩ := ih
    by_cases ha : a ∈ k
    · refine ⟨k,nd,?_⟩
      intro x;rw [List.mem_cons,←h];exact ⟨Or.inr,fun e => e.elim (fun t => t.symm ▸ ha) id⟩
    · exact ⟨a::k,List.nodup_cons.mpr ⟨ha,nd⟩,by intro x;simp only [List.mem_cons,h]⟩

structure Space (P : List (α → α)) : Prop where
  nd : P.Nodup
  full : ∀ D, D ∈ P ↔ bij D

theorem space_exists (l : List α) (all : ∀ a, a ∈ l) (z : α) :
    ∃ P : List (α → α), Space P := by
  obtain ⟨P,nd,h⟩ := trim (maps l z l)
  refine ⟨sub P bij,nd_sub nd _,?_⟩
  intro D
  obtain ⟨E,he,eq⟩ := maps_mem l z all l D
  have m : D ∈ P := (h _).mpr ((show E=D from funext (fun a => eq _ (all a))) ▸ he)
  exact ⟨fun h' => (mem_sub.mp h').2,fun h' => mem_sub.mpr ⟨m,h'⟩⟩

theorem Space.pos {P : List (α → α)} (s : Space P) : 0 < P.length := by
  have h := (s.full id).mpr ⟨fun _ _ h => h,fun a => ⟨a,rfl⟩⟩
  cases P with
  | nil => simp at h
  | cons => simp

theorem Space.swap {P : List (α → α)} (s : Space P) (i j : α) (f : (α → α) → Nat) :
    tot P (fun D => f (flipAt D i j)) = tot P f := by
  let t := fun D => flipAt D i j
  have ht : ∀ D, t (t D) = D := flip_invol i j
  have h : (P.map t).Perm P := by
    apply Recipe.perm_of_nodup _ s.nd
    · intro D
      constructor
      · intro hm;obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hm
        exact (s.full _).mpr (flip_bij ((s.full _).mp hE) i j)
      · intro hm
        exact List.mem_map.mpr ⟨t D,(s.full _).mpr (flip_bij ((s.full _).mp hm) i j),ht _⟩
    · exact map_nd s.nd (fun _ _ _ _ eq => (ht _).symm.trans ((congrArg t eq).trans (ht _)))
  exact (Recipe.total_map f t P).symm.trans (Recipe.total_perm _ h)

end
end Coverage
