import HallGrowth

/-! 一意な分割の組数、各位置にある単独組の個数、行集合ごとの必要枠数。 -/
namespace Coverage
open Multiplication
open scoped Classical
noncomputable section

abbrev Cell (m b : Nat) := Fin m × Fin b
structure Partition (b m : Nat) where
  f : Cell m b → Cell m b
  R : List (Cell m b)
  groups : Groups f R
  anchor : Fin b
  rigid : ∀ σ : Fin b → Fin m → Fin m, (∀ r, σ anchor r = r) →
    (∀ p r r', σ p r = σ p r' → r=r') →
    (∀ r p q, f (r,p) = f (r,q) → σ p r = σ q r) → ∀ p r, σ p r = r

variable {b m : Nat}
namespace Partition
def G (P : Partition b m) := P.R.length
def block (P : Partition b m) (x : Cell m b) (p : Fin b) := P.f (x.1,p)=x
def quota (P : Partition b m) (S : Fin m → Prop) := cnt P.R (fun x => S x.1)
def degree (P : Partition b m) (r : Fin m) := cnt P.R (fun x => x.1=r)

private theorem solo_row {P : Partition b m} {x : Cell m b} {p : Fin b}
    (hs : solo P.block p x) {i j : Fin b} (he : P.f (x.1,i) = P.f (x.1,j)) :
    i=p ↔ j=p := by
  constructor
  · intro h;subst i;exact hs.2 j (he.symm.trans hs.1)
  · intro h;subst j;exact hs.2 i (he.trans hs.1)

private theorem solo_eq {P : Partition b m} (hb : 2≤b) {x y : Cell m b} {p : Fin b}
    (hx : solo P.block p x) (hy : solo P.block p y) : x = y := by
  let sw := flipAt (id : Fin m → Fin m) x.1 y.1
  have inj : ∀ a b, sw a = sw b → a=b :=
    (flip_bij (D:=id) ⟨fun _ _ h => h,fun a => ⟨a,rfl⟩⟩ x.1 y.1).1
  let σ := fun (q : Fin b) (r : Fin m) => if (q=p ↔ P.anchor=p) then r else sw r
  have a : ∀ r, σ P.anchor r = r := fun _ => if_pos Iff.rfl
  have d : ∀ q r t, σ q r = σ q t → r=t := by
    intro q r t;unfold σ; split
    · exact id
    · exact inj _ _
  have s : ∀ r i j, P.f (r,i) = P.f (r,j) → σ i r = σ j r := by
    intro r i j he
    by_cases hr : r=x.1
    · subst r;unfold σ;simp only [solo_row hx he]
    by_cases hr' : r=y.1
    · subst r;unfold σ;simp only [solo_row hy he]
    have hs : sw r = r := flip_rest id hr hr'
    simp [σ,hs]
  obtain ⟨q,hq⟩ : ∃ q : Fin b, ¬ (q=p ↔ P.anchor=p) := by
    by_cases h : P.anchor=p
    · obtain ⟨q,hq⟩ := exists_ne (digits b) (digits_nodup b) (by rw [digits_length];omega) p
      exact ⟨q,fun e => hq (e.mpr h)⟩
    · exact ⟨p, fun e => h (e.mp rfl)⟩
  have e := P.rigid σ a d s q x.1
  have eq : y.1 = x.1 := by
    unfold σ sw at e
    rw [if_neg hq,flip_i] at e
    exact e
  have h' := hy.1
  unfold block at h';rw [eq] at h'
  exact hx.1.symm.trans h'

theorem family (P : Partition b m) (hb : 2 ≤ b) : Family P.R P.block m := by
  refine ⟨fun x hx => ⟨x.2,P.groups.fixed _ hx⟩,?_,?_⟩
  · intro p;exact cnt_unique P.groups.nodup (fun _ _ _ _ => solo_eq hb)
  · intro p
    rw [← len_sub];apply Nat.le_trans _ (Nat.le_of_eq (digits_length m))
    apply cards (f:=Prod.fst) (nd_sub P.groups.nodup _) _ (fun _ _ => mem_digits _ _)
    intro x hx y hy he
    have h : P.f (x.1,p)=x := (mem_sub.mp hx).2
    rw [he] at h
    exact h.symm.trans (mem_sub.mp hy).2

theorem pair_bound (P : Partition b m) {r s : Fin m} (ne : r≠s) :
    P.degree r + P.degree s ≤ b+1 := by
  let rows := [r,s]
  have nd : rows.Nodup := by simp [rows,ne]
  let L := (digits b).erase P.anchor
  have hL : L.length=b-1 := by
    unfold L;rw [List.length_erase_of_mem (mem_digits _ _),digits_length]
  let F := free P.f P.R P.anchor rows
  have hf : F.length < b := by
    apply Classical.byContradiction
    intro bad
    have hx : ∀ p, p=P.anchor ∨ p ∈ L := by
      intro p;by_cases h : p=P.anchor
      · exact Or.inl h
      · exact Or.inr ((List.mem_erase_of_ne h).mpr (mem_digits _ _))
    have h0 := P.anchor.isLt
    have enough : 2^0 + (L.length-0)*1 ≤ F.length := by omega
    obtain ⟨σ,a,d,e,p,j,hj⟩ := other_naming P.groups rows nd (h:=1) rfl P.anchor L
      ((digits_nodup b).erase _) hx 0 (Nat.zero_le _) enough
    exact hj (P.rigid σ a d e p j)
  let S := fun x : Cell m b => x.1 ∈ rows
  let A := fun x : Cell m b => P.f (x.1,P.anchor)=x
  have base : cnt P.R (fun x => S x ∧ A x) ≤ 2 := by
    rw [← len_sub]
    change _ ≤ rows.length
    apply cards (f:=Prod.fst) (nd_sub P.groups.nodup _) _ (fun _ hx => (mem_sub.mp hx).2.1)
    intro x hx y hy he
    have h : P.f (x.1,P.anchor)=x := (mem_sub.mp hx).2.2
    rw [he] at h
    exact h.symm.trans (mem_sub.mp hy).2.2
  have rest : cnt P.R (fun x => S x ∧ ¬A x) ≤ F.length := by
    rw [←len_sub]
    apply length_le_of_subset _ _ (nd_sub P.groups.nodup _)
    intro x hx
    obtain ⟨hx,hs,ha⟩ := mem_sub.mp hx
    unfold F free
    apply List.mem_filter.mpr
    exact ⟨List.mem_filter.mpr ⟨hx,decide_eq_true hs⟩,by change ¬P.f (x.1,P.anchor)=x at ha;simp [ha]⟩
  have hsum := cnt_split P.R S A
  have eq : cnt P.R S = P.degree r + P.degree s := by
    unfold degree cnt;rw [← tot_add]
    apply tot_congr
    intro x _
    by_cases h : x.1=r
    · simp [S,rows,h,ne,one]
    · simp [S,rows,h,one]
  omega

theorem sum_degree (P : Partition b m) (S : Fin m → Prop) :
    tot (sub (digits m) S) P.degree = P.quota S := by
  unfold degree quota cnt
  rw [exchange];apply tot_congr
  intro x _
  by_cases hs : S x.1
  · rw [one,if_pos hs]
    exact cnt_eq_one (nd_sub (digits_nodup _) S) x.1 (mem_sub.mpr ⟨mem_digits _ _,hs⟩) rfl
      (fun _ _ e => e.symm)
  · rw [one,if_neg hs]
    apply cnt_zero
    intro r hr he
    exact hs (he.symm ▸ (mem_sub.mp hr).2)

theorem degree_bound (P : Partition b m) (hm : 9 ≤ m)
    (hG : m*b ≤ 2*P.G + 3*(m*m)) (r : Fin m) : 2*P.degree r ≤ b+5*m := by
  let d := P.degree r
  change 2*d ≤ _
  by_cases low : 2*d ≤ b+1
  · omega
  let c := 2*d-(b+1)
  have key : ∀ s ∈ digits m, P.degree s+d ≤ (b+1) + c * one (s=r) := by
    intro s _
    by_cases e : s=r
    · subst s;rw [one,if_pos rfl,Nat.mul_one]
      change d+d ≤ _;unfold c;omega
    · rw [one,if_neg e,Nat.mul_zero,Nat.add_zero];exact P.pair_bound e
  have s := P.sum_degree (fun _ => True)
  have t : sub (digits m) (fun _ => True) = digits m :=
    List.filter_eq_self.mpr (fun _ _ => by simp)
  unfold quota at s
  rw [t,cnt_all (fun _ _ => trivial)] at s
  have unit : cnt (digits m) (fun s => s=r) = 1 :=
    cnt_eq_one (digits_nodup _) r (mem_digits _ _) rfl (fun _ _ e => e)
  have h := tot_le key
  unfold cnt at unit
  rw [tot_add,tot_add,tot_const,tot_const,tot_mul,unit,Nat.mul_one,digits_length,s,
    Nat.mul_add,Nat.mul_one] at h
  apply Classical.byContradiction
  intro bad
  have u := Nat.mul_le_mul_left (m-2) (show b+5*m+1 ≤ 2*d by omega)
  have u1 : (m-2)*(b+5*m+1)+2*(b+5*m+1) = m*(b+5*m+1) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (show 2≤m by omega)]
  have u2 : (m-2)*(2*d)+2*(2*d) = m*(2*d) := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (show 2≤m by omega)]
  rw [Nat.mul_add m,Nat.mul_add m,Nat.mul_one,Nat.mul_left_comm m 5] at u1
  rw [Nat.mul_left_comm m 2] at u2
  have v := Nat.mul_le_mul_right m hm
  unfold G at hG
  unfold c at h
  omega

theorem quota_bound (P : Partition b m) (hm : 9 ≤ m)
    (hG : m*b ≤ 2*P.G+3*(m*m)) (S : Fin m → Prop) :
    2*P.quota S ≤ cnt (digits m) S * b + 5*m := by
  rw [← sum_degree,←tot_mul]
  let L := sub (digits m) S
  have hl : L.length = cnt (digits m) S := len_sub _ _
  have hm' := cnt_max (digits m) S
  rw [digits_length] at hm'
  by_cases ex : ∃ r, b+1 < 2*P.degree r
  · obtain ⟨r,h⟩ := ex
    have h1 : ∀ s ∈ L, 2*P.degree s ≤ b + (5*m) * one (s=r) := by
      intro s _
      by_cases e : s=r
      · rw [one,if_pos e,Nat.mul_one];exact P.degree_bound hm hG s
      · have u := P.pair_bound e
        rw [one,if_neg e,Nat.mul_zero];omega
    have h2 := tot_le h1
    rw [tot_add,tot_const,hl,tot_mul L (fun s => one (s=r))] at h2
    have h3 : cnt L (fun s => s=r) ≤ 1 :=
      cnt_unique (nd_sub (digits_nodup _) _) (fun _ _ _ _ h1 h2 => h1.trans h2.symm)
    have h4 := Nat.mul_le_mul_left (5*m) h3
    rw [Nat.mul_one] at h4
    exact Nat.le_trans h2 (Nat.add_le_add_left h4 _)
  · have h1 : ∀ s ∈ L, 2*P.degree s ≤ b+1 := fun s _ =>
      Nat.le_of_not_gt (fun e => ex ⟨s,e⟩)
    have h2 := tot_le h1
    rw [tot_const,hl,Nat.mul_add,Nat.mul_one] at h2
    exact Nat.le_trans h2 (Nat.add_le_add_left (by omega) _)

#print axioms family
#print axioms quota_bound
end Partition
end
end Coverage
