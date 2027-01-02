import any_base

/-! §8 の有限集合の数え上げ。リストは重複しない列挙で表す。 -/
namespace Coverage
open Multiplication
open scoped Classical
noncomputable section
variable {α β : Type}
abbrev tot {α : Type} (l : List α) (f : α → Nat) := Recipe.total f l
def one (p : Prop) : Nat := if p then 1 else 0
def cnt (l : List α) (p : α → Prop) := tot l (fun a => one (p a))
def sub (l : List α) (p : α → Prop) : List α := l.filter fun a => decide (p a)
@[simp] theorem mem_sub {l : List α} {p : α → Prop} {x} : x ∈ sub l p ↔ x ∈ l ∧ p x := by simp [sub]
theorem nd_sub {l : List α} (h : l.Nodup) (p : α → Prop) : (sub l p).Nodup :=
  h.sublist (List.filter_sublist _)
theorem len_sub (l : List α) (p : α → Prop) : (sub l p).length = cnt l p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (List.filter _ _).length = one (p a) + cnt l p
    rw [List.filter_cons]
    unfold sub at ih
    by_cases h : p a <;> simp [one,h,ih,Nat.add_comm]
theorem tot_congr {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) :
    tot l f = tot l g := Recipe.total_congr h
theorem tot_le {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    tot l f ≤ tot l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    exact Nat.add_le_add (h _ (List.mem_cons_self ..)) (ih fun _ hb => h _ (List.mem_cons_of_mem _ hb))
theorem tot_add (l : List α) (f g : α → Nat) :
    tot l (fun a => f a + g a) = tot l f + tot l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change _ + tot l _ = (_ + tot l _) + (_ + tot l _)
    rw [ih];simp only [];omega
theorem tot_mul (l : List α) (f : α → Nat) (c : Nat) :
    tot l (fun a => c * f a) = c * tot l f := by
  induction l with
  | nil => exact (Nat.mul_zero c).symm
  | cons a l ih =>
    change _ + tot l _ = c * (f a + tot l f)
    rw [ih,Nat.mul_add]
theorem tot_const (l : List α) (n : Nat) :
    tot l (fun _ => n) = l.length * n := by
  induction l with
  | nil => exact (Nat.zero_mul n).symm
  | cons a l ih =>
    change n + tot l _ = _
    rw [ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem exchange (l : List α) (k : List β) (f : α → β → Nat) :
    tot l (fun a => tot k (f a)) = tot k (fun b => tot l (fun a => f a b)) := by
  induction l with
  | nil => change 0 = tot k (fun _ => 0);rw [tot_const, Nat.mul_zero]
  | cons a l ih =>
    change tot k _ + tot l _ = tot k (fun b => f a b + tot l _)
    rw [ih,tot_add]
theorem cnt_le {l : List α} {p q : α → Prop} (h : ∀ a ∈ l, p a → q a) :
    cnt l p ≤ cnt l q := by
  apply tot_le
  intro a ha
  simp only [one]
  split
  · rename_i he; rw [if_pos (h a ha he)];exact Nat.le_refl _
  · omega
theorem cnt_congr {l : List α} {p q : α → Prop} (h : ∀ a ∈ l, p a ↔ q a) :
    cnt l p = cnt l q :=
  Nat.le_antisymm (cnt_le fun a ha => (h a ha).mp) (cnt_le fun a ha => (h a ha).mpr)
theorem cnt_sub (l : List α) (p q : α → Prop) :
    cnt (sub l p) q = cnt l (fun x => p x ∧ q x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold sub at *
    rw [List.filter_cons]
    change _ = one (p a ∧ q a) + cnt l _
    by_cases h : p a
    · simp only [h,decide_True,if_true,true_and]
      exact congrArg (one (q a) + ·) (by simpa only [] using ih)
    · simp [h,ih,one]
theorem cnt_all {l : List α} {p : α → Prop} (h : ∀ x ∈ l, p x) : cnt l p = l.length := by
  rw [← len_sub,show sub l p = l from List.filter_eq_self.mpr (fun a ha => decide_eq_true (h a ha))]
theorem cnt_max (l : List α) (p : α → Prop) : cnt l p ≤ l.length := by
  rw [← len_sub]; apply List.length_filter_le
theorem cnt_zero {l : List α} {p : α → Prop} (h : ∀ a ∈ l, ¬ p a) : cnt l p = 0 := by
  have he : sub l p = [] := by
    cases eq : sub l p with
    | nil => rfl
    | cons a t =>
      have h' := mem_sub.mp (show a ∈ sub l p from eq.symm ▸ List.mem_cons_self ..)
      exact False.elim (h _ h'.1 h'.2)
  rw [← len_sub,he]; rfl
theorem cnt_pos {l : List α} {p : α → Prop} : 0 < cnt l p ↔ ∃ a ∈ l, p a := by
  rw [← len_sub]
  constructor
  · intro h; cases e : sub l p with
    | nil => rw [e] at h; exact False.elim (Nat.lt_irrefl _ h)
    | cons a t => exact ⟨a,mem_sub.mp (show a ∈ sub l p by rw [e];simp)⟩
  · rintro ⟨a,ha,hp⟩
    have e : a ∈ sub l p := mem_sub.mpr ⟨ha,hp⟩
    cases eq : sub l p with
    | nil => rw [eq] at e;simp at e
    | cons b t => simp
theorem cnt_split (l : List α) (p q : α → Prop) :
    cnt l (fun x => p x ∧ q x) + cnt l (fun x => p x ∧ ¬ q x) = cnt l p := by
  unfold cnt; rw [← tot_add];apply tot_congr
  intro x _; by_cases hp : p x <;> by_cases hq : q x <;> simp [one,hp,hq]
theorem cnt_compl (l : List α) (p : α → Prop) :
    cnt l p + cnt l (fun a => ¬ p a) = l.length := by
  simpa only [true_and,cnt_all (p:=fun _ : α => True) (l:=l) (fun _ _ => trivial)] using
    cnt_split l (fun _ => True) p
theorem cnt_unique {l : List α} {p : α → Prop} (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, p a → p b → a = b) : cnt l p ≤ 1 := by
  rw [← len_sub]
  have hn := nd_sub nd p
  cases e : sub l p with
  | nil => simp
  | cons a l' =>
    cases l' with
    | nil => simp
    | cons b t =>
      have ha := mem_sub.mp (show a ∈ sub l p by rw [e];simp)
      have hb := mem_sub.mp (show b ∈ sub l p by rw [e];simp)
      rw [e,h a ha.1 b hb.1 ha.2 hb.2] at hn
      simp at hn
theorem cnt_eq_one {l : List α} {p : α → Prop} (nd : l.Nodup) (a : α) (ha : a ∈ l)
    (hp : p a) (h : ∀ b ∈ l, p b → b = a) : cnt l p = 1 :=
  Nat.le_antisymm (cnt_unique nd fun _ hx _ hy h₁ h₂ => (h _ hx h₁).trans (h _ hy h₂).symm)
    (cnt_pos.mpr ⟨a,ha,hp⟩)
theorem cnt_twice {l : List α} {p : α → Prop} (a b : α) (ha : a ∈ l) (hb : b ∈ l)
    (hp : p a) (hq : p b) (ne : a ≠ b) : 2 ≤ cnt l p := by
  have x := cnt_pos (l:=l) (p:=fun z => p z ∧ z = a) |>.mpr ⟨a,ha,hp,rfl⟩
  have y := cnt_pos (l:=l) (p:=fun z => p z ∧ z ≠ a) |>.mpr ⟨b,hb,hq,Ne.symm ne⟩
  rw [← cnt_split l p (fun z => z = a)]
  exact Nat.add_le_add x y
theorem cnt_map (l : List α) (f : α → β) (p : β → Prop) :
    cnt (l.map f) p = cnt l (fun a => p (f a)) := Recipe.total_map _ _ _
theorem cnt_perm {l l' : List α} (h : l.Perm l') (p : α → Prop) : cnt l p = cnt l' p :=
  Recipe.total_perm _ h
theorem map_nd {l : List α} {f : α → β} (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun ha hb hn he => hn (h _ ha _ hb he)) nd)
theorem cards {l : List α} {k : List β} {f : α → β} (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) (hk : ∀ a ∈ l, f a ∈ k) :
    l.length ≤ k.length := by
  rw [← List.length_map (f:=f)]
  apply length_le_of_subset _ _ (map_nd nd h)
  intro b hb; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb; exact hk a ha

end
end Coverage
