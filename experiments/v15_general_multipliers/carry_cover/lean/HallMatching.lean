import HallCount

/-! 近傍の個数から全域マッチングを取り出す有限版ホールの定理。 -/
namespace Coverage
open Multiplication
open scoped Classical
noncomputable section
variable {α β : Type}
def nbr (l : List α) (E : α → β → Prop) (p : α → Prop) (y : β) := ∃ x ∈ l, p x ∧ E x y
def hall (l : List α) (k : List β) (E : α → β → Prop) :=
  ∀ p : α → Prop, cnt l p ≤ cnt k (nbr l E p)

private theorem reduced {l : List α} {k : List β} {E : α → β → Prop}
    (h : hall l k E) (p : α → Prop) : hall (sub l p) (sub k (nbr l E p)) E := by
  intro q
  rw [cnt_sub,cnt_sub]
  refine Nat.le_trans (h _) (cnt_le ?_)
  intro y _
  rintro ⟨x,hx,⟨hp,hq⟩,he⟩
  exact ⟨⟨x,hx,hp,he⟩,x,mem_sub.mpr ⟨hx,hp⟩,hq,he⟩

private theorem remainder {l : List α} {k : List β} {E : α → β → Prop}
    (h : hall l k E) (p : α → Prop) (he : cnt l p = cnt k (nbr l E p)) :
    hall (sub l (fun a => ¬p a)) (sub k (fun b => ¬nbr l E p b)) E := by
  intro q
  rw [cnt_sub,cnt_sub]
  let u := fun x => p x ∨ q x
  have hu := h u
  rw [← cnt_split l u p,← cnt_split k (nbr l E u) (nbr l E p)] at hu
  have h₁ : cnt l (fun a => u a ∧ p a) = cnt l p := by
    apply cnt_congr;intro a _;unfold u; exact ⟨And.right, fun h' => ⟨Or.inl h',h'⟩⟩
  have h₂ : cnt l (fun a => u a ∧ ¬ p a) = cnt l (fun a => ¬p a ∧ q a) := by
    apply cnt_congr;intro a _;unfold u
    exact ⟨fun hs => ⟨hs.2,hs.1.resolve_left hs.2⟩,fun hs => ⟨Or.inr hs.2,hs.1⟩⟩
  have h₃ := cnt_le (l:=k) (p:=fun a => nbr l E u a ∧ nbr l E p a) (q:=nbr l E p)
    (fun _ _ hs => hs.2)
  rw [h₁,h₂,he] at hu
  refine Nat.le_trans (m:=cnt k (fun a => nbr l E u a ∧ ¬nbr l E p a)) (by omega) (cnt_le ?_)
  intro y _
  rintro ⟨⟨x,hx,h',he'⟩,hn⟩
  have hf : ¬p x := fun e => hn ⟨x,hx,e,he'⟩
  exact ⟨hn,x,mem_sub.mpr ⟨hx,hf⟩,h'.resolve_left hf,he'⟩

private theorem slack {l : List α} {k : List β} {E : α → β → Prop} {x : α} {y : β}
    (h : hall l k E) (hx : x ∈ l) (nk : k.Nodup)
    (hs : ¬∃ p, 0 < cnt l p ∧ cnt l p < l.length ∧ cnt l p = cnt k (nbr l E p)) :
    hall (sub l (fun a => a ≠ x)) (sub k (fun b => b ≠ y)) E := by
  intro p
  rw [cnt_sub,cnt_sub]
  let q := fun a => a ≠ x ∧ p a
  by_cases hp : 0 < cnt l q
  · have small : cnt l q < l.length := by
      have h' := cnt_compl l q
      have h'' : 0 < cnt l (fun a => ¬ q a) :=
        cnt_pos.mpr ⟨x,hx,fun e => e.1 rfl⟩
      omega
    have hh := h q
    have strict := fun e => hs ⟨q,hp,small,e⟩
    have bigger := Nat.lt_of_le_of_ne hh strict
    have h1 := cnt_unique (p:=fun a => nbr l E q a ∧ a = y) nk
      (fun _ _ _ _ e f => e.2.trans f.2.symm)
    have h2 := cnt_split k (nbr l E q) (fun a => a = y)
    refine Nat.le_trans (m:=cnt k (fun a => nbr l E q a ∧ ¬a = y)) ?_ (cnt_le ?_)
    · change cnt l q ≤ _
      omega
    · intro b _
      rintro ⟨⟨a,ha,⟨hn,hp⟩,he⟩,hn'⟩
      exact ⟨hn',a,mem_sub.mpr ⟨ha,hn⟩,hp,he⟩
  · change cnt l q ≤ _
    omega

def matched (l : List α) (k : List β) (E : α → β → Prop) (f : α → β) :=
  (∀ a ∈ l, f a ∈ k ∧ E a (f a)) ∧ ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b

private theorem combine {l : List α} {k : List β} {E : α → β → Prop}
    {p : α → Prop} {q : β → Prop} {f g : α → β}
    (hf : matched (sub l p) (sub k q) E f)
    (hg : matched (sub l (fun a => ¬p a)) (sub k (fun b => ¬q b)) E g) :
    ∃ F, matched l k E F := by
  refine ⟨fun a => if p a then f a else g a,?_,?_⟩
  · intro a ha;simp only [];by_cases h : p a
    · rw [if_pos h]
      have t := hf.1 a (mem_sub.mpr ⟨ha,h⟩)
      exact ⟨(mem_sub.mp t.1).1,t.2⟩
    · rw [if_neg h]
      have t := hg.1 a (mem_sub.mpr ⟨ha,h⟩)
      exact ⟨(mem_sub.mp t.1).1,t.2⟩
  · intro a ha b hb h;simp only [] at h
    by_cases pa : p a <;> by_cases pb : p b
    · rw [if_pos pa,if_pos pb] at h
      exact hf.2 a (mem_sub.mpr ⟨ha,pa⟩) b (mem_sub.mpr ⟨hb,pb⟩) h
    · rw [if_pos pa,if_neg pb] at h
      have qa := (mem_sub.mp (hf.1 a (mem_sub.mpr ⟨ha,pa⟩)).1).2
      have qb := (mem_sub.mp (hg.1 b (mem_sub.mpr ⟨hb,pb⟩)).1).2
      exact False.elim (qb (h ▸ qa))
    · rw [if_neg pa,if_pos pb] at h
      have qa := (mem_sub.mp (hg.1 a (mem_sub.mpr ⟨ha,pa⟩)).1).2
      have qb := (mem_sub.mp (hf.1 b (mem_sub.mpr ⟨hb,pb⟩)).1).2
      exact False.elim (qa (h.symm ▸ qb))
    · rw [if_neg pa,if_neg pb] at h
      exact hg.2 a (mem_sub.mpr ⟨ha,pa⟩) b (mem_sub.mpr ⟨hb,pb⟩) h

theorem marriage [Nonempty β] (l : List α) (k : List β) (nk : k.Nodup)
    (E : α → β → Prop) (h : hall l k E) : ∃ f, matched l k E f := by
  generalize e : l.length = n
  induction n using Nat.strongRecOn generalizing l k with
  | ind n ih =>
    by_cases ht : ∃ p, 0 < cnt l p ∧ cnt l p < l.length ∧ cnt l p = cnt k (nbr l E p)
    · obtain ⟨p,hpos,hlt,he⟩ := ht
      have c := cnt_compl l p
      obtain ⟨f,hf⟩ := ih _ (by rw [len_sub];omega) _ _ (nd_sub nk _) (reduced h p) rfl
      obtain ⟨g,hg⟩ := ih _ (by rw [len_sub];omega) _ _ (nd_sub nk _) (remainder h p he) rfl
      exact combine hf hg
    · cases l with
      | nil => exact ⟨fun _ => Classical.choice inferInstance,by simp [matched]⟩
      | cons x l =>
        have hx := List.mem_cons_self x l
        have pos := cnt_pos (l:=x::l) (p:=fun a => a=x) |>.mpr ⟨x,hx,rfl⟩
        obtain ⟨y,hy,a,_,eq,he⟩ := cnt_pos.mp (Nat.lt_of_lt_of_le pos (h _))
        change a=x at eq;subst a
        have c := cnt_compl (x::l) (fun a => a = x)
        obtain ⟨g,hg⟩ := ih _ (by rw [len_sub];simp only [ne_eq];omega) _ _ (nd_sub nk _) (slack (y:=y) h hx nk ht) rfl
        apply combine (f:=fun _ => y) (p:=fun a => a=x) (q:=fun b => b=y) _ hg
        constructor
        · intro a ha;rw [(mem_sub.mp ha).2]; exact ⟨mem_sub.mpr ⟨hy,rfl⟩,he⟩
        · intro a ha b hb _
          exact (mem_sub.mp ha).2.trans (mem_sub.mp hb).2.symm

#print axioms marriage
end
end Coverage
