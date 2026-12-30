import HallSpace

/-!
被覆数 Y の小さい順列を数える。内側の桁 i と外側の桁 j を交換すると、
各新規被覆は交換後の i だけから到達できる。逆向きに数えれば上界が得られる。
この評価は実数上の集中不等式を使わない。
-/
namespace Coverage
open Multiplication
open scoped Classical
noncomputable section
variable {α β : Type}
def solo (B : β → α → Prop) (p : α) (x : β) := B x p ∧ ∀ y, B x y → y = p
structure Family (R : List β) (B : β → α → Prop) (m : Nat) : Prop where
  member : ∀ x ∈ R, ∃ p, B x p
  singles : ∀ p, cnt R (solo B p) ≤ 1
  narrow : ∀ p, cnt R (fun x => B x p) ≤ m
structure Cut (T U : List α) : Prop where
  distinct : T.Nodup
  outside : ∀ j ∈ U, j ∉ T
  full : ∀ i, i ∈ T ∨ i ∈ U

variable {T U : List α} {m : Nat} {R : List β} {B : β → α → Prop} {D : α → α}
def hit (T : List α) (B : β → α → Prop) (D : α → α) (x : β) := ∃ i ∈ T, B x (D i)
def cov (T : List α) (R : List β) (B : β → α → Prop) (D : α → α) := cnt R (hit T B D)
def gain (T : List α) (R : List β) (B : β → α → Prop) (D : α → α) (j : α) :=
  cnt R fun x => ¬hit T B D x ∧ B x (D j)
def loss (T : List α) (R : List β) (B : β → α → Prop) (D : α → α) (i : α) :=
  cnt R fun x => B x (D i) ∧ ∀ k ∈ T, B x (D k) → k=i

theorem gain_lower (H : Family R B m) (C : Cut T U) (d : bij D) :
    2*R.length ≤ tot U (gain T R B D) + U.length + 2 * cov T R B D := by
  have hh : ∀ x ∈ R, 2 * one (¬ hit T B D x) ≤
      cnt U (fun j => ¬hit T B D x ∧ B x (D j)) + cnt U (fun j => solo B (D j) x) := by
    intro x _hx
    by_cases a : hit T B D x
    · simp [one,a]
    rw [one,if_pos a]
    have loc : ∀ j, B x (D j) → j ∈ U := fun j h =>
      (C.full j).resolve_left (fun hj => a ⟨j,hj,h⟩)
    obtain ⟨p,hp⟩ := H.member x _hx
    obtain ⟨j,rfl⟩ := d.2 p
    have hj := loc j hp
    by_cases hs : ∀ y, B x y → y = D j
    · apply Nat.add_le_add (a:=1) (c:=1)
      · apply cnt_pos.mpr; exact ⟨j,hj,a,hp⟩
      · apply cnt_pos.mpr; exact ⟨j,hj,hp,hs⟩
    obtain ⟨q,hq⟩ := Classical.not_forall.mp hs
    obtain ⟨k,rfl⟩ := d.2 q
    have hk : B x (D k) := Classical.byContradiction (fun h => hq (fun e => False.elim (h e)))
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact cnt_twice j k hj (loc k hk) ⟨a,hp⟩ ⟨a,hk⟩ (fun eq => hq (fun _ => congrArg D eq.symm))
  have h := tot_le hh
  unfold cnt at h
  rw [tot_mul,tot_add,exchange,exchange R U (fun x j => one (solo B (D j) x))] at h
  have sl := tot_le (l:=U) (f:=fun j => cnt R (solo B (D j))) (g:=fun _ => 1)
    (fun j _ => H.singles (D j))
  rw [tot_const,Nat.mul_one] at sl
  change 2 * cnt R (fun x => ¬hit T B D x) ≤ tot U (gain T R B D) + tot U (fun j => cnt R (solo B (D j))) at h
  have c := cnt_compl R (hit T B D)
  unfold cov;omega

theorem loss_upper (C : Cut T U) :
    tot T (loss T R B D) ≤ cov T R B D := by
  unfold loss cnt
  rw [exchange]
  apply tot_le
  intro x _hx
  by_cases h : hit T B D x
  · rw [one,if_pos h]
    apply cnt_unique C.distinct
    intro i _ j hj hi h'
    exact (hi.2 j hj h'.1).symm
  · rw [one,if_neg h]
    apply Nat.le_of_eq;apply cnt_zero
    exact fun i hi e => h ⟨i,hi,e.1⟩

theorem gain_loss (C : Cut T U) (R : List β) (B : β → α → Prop) (D : α → α)
    (i j : α) (hj : j ∈ U) : gain T R B D j ≤ loss T R B (flipAt D i j) i := by
  apply cnt_le
  intro x _ h;refine ⟨by rw [flip_i];exact h.2,?_⟩
  intro k hk he;by_cases e : k=i
  · exact e
  have hj' : k ≠ j := fun eq => C.outside j hj (eq ▸ hk)
  rw [flip_rest _ e hj'] at he
  exact False.elim (h.1 ⟨k,hk,he⟩)

theorem cov_increase (H : Family R B m) (C : Cut T U) (D : α → α) (i j : α) (hj : j ∈ U) :
    cov T R B (flipAt D i j) ≤ cov T R B D + m := by
  unfold cov;rw [← cnt_split _ _ (hit T B D)]
  apply Nat.add_le_add
  · exact cnt_le fun _ _ h => h.2
  · apply Nat.le_trans _ (H.narrow (D j));apply cnt_le
    intro x _;rintro ⟨⟨k,hk,h⟩,hn⟩
    by_cases e : k=i
    · subst k;rw [flip_i] at h;exact h
    rw [flip_rest _ e (fun (eq : k=j) => C.outside j hj (eq ▸ hk))] at h
    exact False.elim (hn ⟨k,hk,h⟩)

def below (T : List α) (R : List β) (B : β → α → Prop) (r : Nat) (D : α → α) :=
  cov T R B D < r

def outgoing (T : List α) (R : List β) (B : β → α → Prop) (r : Nat) (D : α → α) (j : α) :=
  if below T R B r D then gain T R B D j else 0
def incoming (T : List α) (R : List β) (B : β → α → Prop) (r : Nat) (D : α → α) (i : α) :=
  if below T R B r D then loss T R B D i else 0

theorem crossings (H : Family R B m) (C : Cut T U) {P : List (α → α)} (sp : Space P) (r : Nat) :
    tot P (fun D => T.length * tot U (outgoing T R B r D)) ≤
    tot P (fun D => U.length * tot T (incoming T R B (r+m) D)) := by
  have h : ∀ j ∈ U, ∀ i ∈ T,
      tot P (fun D => outgoing T R B r D j) ≤ tot P (fun D => incoming T R B (r+m) D i) := by
    intro j hj i _
    rw [← sp.swap i j (fun D => incoming T R B (r+m) D i)]
    apply tot_le;intro D _
    unfold outgoing incoming
    by_cases h : below T R B r D
    · have h' : below T R B (r+m) (flipAt D i j) := by
        unfold below at *;have := cov_increase H C D i j hj;omega
      rw [if_pos h,if_pos h'];exact gain_loss C _ _ _ _ _ hj
    · rw [if_neg h];omega
  have hh := tot_le (l:=U)
    (f:=fun j => tot T (fun _ => tot P fun D => outgoing T R B r D j))
    (g:=fun _ => tot T (fun i => tot P fun D => incoming T R B (r+m) D i))
    (fun j hj => tot_le (h j hj))
  simp only [tot_const] at hh
  rw [tot_mul,exchange,exchange T P] at hh
  rw [tot_mul,tot_mul P (fun D => tot T (incoming T R B (r+m) D))]
  exact hh

theorem growth (H : Family R B m) (C : Cut T U) {P : List (α → α)} (sp : Space P)
    (r : Nat) (hr : 0 < r+m) (hu : 0 < U.length)
    (budget : 4*(U.length*(r+m)) + 3*(T.length*(U.length+2*r)) ≤ 3*(T.length*(2*R.length))) :
    4 * cnt P (below T R B r) ≤ 3 * cnt P (below T R B (r+m)) := by
  let A := U.length * (r+m)
  have lo : ∀ D ∈ P, A * (4 * one (below T R B r D)) ≤
      3 * (T.length * tot U (outgoing T R B r D)) := by
    intro D hD
    by_cases h : below T R B r D
    · rw [one,if_pos h,Nat.mul_one,Nat.mul_comm A]
      have e : outgoing T R B r D = gain T R B D := by funext j;exact if_pos h
      rw [e]
      have lower := gain_lower H C ((sp.full _).mp hD)
      have hh : 2*R.length ≤ tot U (gain T R B D) + (U.length+2*r) := by unfold below at h;omega
      have h' := Nat.mul_le_mul_left T.length hh
      rw [Nat.mul_add] at h'
      unfold A;omega
    · rw [one,if_neg h,Nat.mul_zero];omega
  have hi : ∀ D ∈ P, U.length * tot T (incoming T R B (r+m) D) ≤
      A * one (below T R B (r+m) D) := by
    intro D _
    by_cases h : below T R B (r+m) D
    · have e : incoming T R B (r+m) D = loss T R B D := by funext i;exact if_pos h
      rw [one,if_pos h,Nat.mul_one,e]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (loss_upper C) (Nat.le_of_lt h))
    · have e : incoming T R B (r+m) D = fun _ => 0 := by funext i;exact if_neg h
      rw [e,tot_const,Nat.mul_zero,Nat.mul_zero];omega
  have h1 := tot_le lo
  have h2 := tot_le hi
  rw [tot_mul,tot_mul,tot_mul] at h1
  rw [tot_mul P (fun D => one (below T R B (r+m) D)) A] at h2
  apply Nat.le_of_mul_le_mul_left (c:=A) _ (Nat.mul_pos hu hr)
  rw [Nat.mul_left_comm A 3]
  exact Nat.le_trans h1 (Nat.mul_le_mul_left 3 (Nat.le_trans (crossings H C sp r) h2))

#print axioms growth
end
end Coverage
