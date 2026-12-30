import HallGrowth

/-! ⌈7m/2⌉ 回の比較で悪い割り当ての割合を (11/30)ᵐ 以下に抑える。 -/
namespace Coverage
open scoped Classical
noncomputable section
variable {α β : Type}

private theorem reserve {u t m : Nat} (hm : 9 ≤ m)
    (ht : 62*m ≤ t) (hu : 64*m ≤ u) (hb : 64*m*m ≤ t+u) :
    u*(18*(m*m) + 14*m) + t*(36*(m*m)+15*m) + 3*(t*u) ≤ m*(t*u) := by
  have hm' := Nat.mul_le_mul_right (t*u) hm
  have hh := Nat.mul_le_mul_left m hm
  have h1 : 18*(m*m)+14*m ≤ 20*(m*m) := by rw [Nat.mul_comm m 9] at hh;omega
  have h2 : 36*(m*m)+15*m ≤ 38*(m*m) := by rw [Nat.mul_comm m 9] at hh;omega
  have h3 := Nat.mul_le_mul_left u h1
  have h4 := Nat.mul_le_mul_left t h2
  have h5 := Nat.mul_le_mul_right (64*m) hm
  rw [Nat.mul_comm m (64*m)] at h5
  by_cases h : 280*m ≤ t
  · have h6 := Nat.mul_le_mul_right (m*u) h
    have h7 := Nat.mul_le_mul_right (m*t) hu
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h3 h4 h6 h7 hm' ⊢
    simp only [←Nat.mul_assoc] at h3 h4 h6 h7 hm' ⊢
    omega
  · have h6 := Nat.mul_le_mul_right (m*u) ht
    have h7 := Nat.mul_le_mul_right (m*t) (show 280*m ≤ u by rw [←Nat.mul_assoc 9 64 m] at h5;omega)
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h3 h4 h6 h7 hm' ⊢
    simp only [←Nat.mul_assoc] at h3 h4 h6 h7 hm' ⊢
    omega

theorem crossing_budget {b m k g G r t u : Nat}
    (hm : 9 ≤ m) (hb : 64*m*m ≤ b) (hk : 0 < k) (hk' : k < m)
    (ht : t*m ≤ k*b) (ht' : k*b ≤ t*m+2*(m*m)) (h : t+u=b)
    (hg : 2*g ≤ k*b+5*m) (hG : m*b ≤ 2*G+3*(m*m)) (hr : 2*r ≤ 2*g+7*(m*m)) :
    0 < u ∧ 4*(u*(r+m))+3*(t*(u+2*r)) ≤ 3*(t*(2*G)) := by
  subst b
  have h1 := Nat.mul_le_mul_right (t+u) hk
  have h2 := Nat.mul_le_mul_right (t+u) hk'
  rw [Nat.succ_mul] at h2
  have ht0 : 62*m ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
    rw [Nat.mul_comm m,Nat.mul_comm m t]
    rw [Nat.mul_assoc] at hb ⊢
    rw [Nat.one_mul] at h1
    omega
  have hu0 : 64*m ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
    rw [Nat.mul_comm m,Nat.mul_comm m u]
    rw [Nat.mul_add m] at h2
    rw [Nat.mul_comm m t,Nat.mul_comm m u] at h2
    omega
  refine ⟨by omega,?_⟩
  have hv := reserve hm ht0 hu0 hb
  have bound : 2*r ≤ t*m + 9*(m*m)+5*m := by omega
  have hx := Nat.mul_le_mul_left u bound
  have hy := Nat.mul_le_mul_left t bound
  have hz := Nat.mul_le_mul_left t hG
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hx hy hz hv ⊢
  simp only [←Nat.mul_assoc] at hx hy hz hv ⊢
  omega

private theorem ratio (m : Nat) :
    30^m * 3^((7*m+1)/2) ≤ 11^m * 4^((7*m+1)/2) := by
  have h : ∀ k, 30^(2*k)*3^(7*k) ≤ 11^(2*k)*4^(7*k) := by
    intro k
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  let k := m / 2
  have e : m = 2*k ∨ m = 2*k+1 := by unfold k;omega
  rcases e with ha | ha
  · rw [show (7*m+1)/2=7*k by omega,ha]
    exact h k
  · rw [show (7*m+1)/2=7*k+4 by omega,ha,
      Nat.pow_add 30,Nat.pow_add 3,Nat.pow_add 11,Nat.pow_add 4]
    rw [Nat.mul_assoc,Nat.mul_left_comm (30^1),←Nat.mul_assoc,
      Nat.mul_assoc (11^(2*k)),Nat.mul_left_comm (11^1),←Nat.mul_assoc (11^(2*k))]
    exact Nat.mul_le_mul (h k) (by decide)

theorem tail {b m k g : Nat} {T U : List α} {R : List β} {B : β → α → Prop}
    {P : List (α → α)} (sp : Space P) (H : Family R B m) (C : Cut T U)
    (hm : 9 ≤ m) (hb : 64*m*m ≤ b) (hk : 0 < k) (hk' : k < m)
    (ht : T.length*m ≤ k*b) (ht' : k*b ≤ T.length*m+2*(m*m)) (h : T.length+U.length=b)
    (hg : 2*g ≤ k*b+5*m) (hG : m*b ≤ 2*R.length+3*(m*m)) :
    30^m * cnt P (below T R B g) ≤ 11^m * P.length := by
  let A := fun n => cnt P (below T R B (g+n*m))
  have hsteps : ∀ n, 2*n≤7*m+1 → 4^n * A 0 ≤ 3^n * A n := by
    intro n;induction n with
    | zero => exact fun _ => Nat.le_refl _
    | succ n ih =>
      intro hn
      have hn' : 2*n≤7*m := by omega
      have hr : 2*(g+n*m) ≤ 2*g+7*(m*m) := by
        have hn'' := Nat.mul_le_mul_right m hn'
        rw [Nat.mul_assoc,Nat.mul_assoc] at hn''
        rw [Nat.mul_add];exact Nat.add_le_add_left hn'' _
      obtain ⟨pos,ok⟩ := crossing_budget hm hb hk hk' ht ht' h hg hG hr
      have g1 : 4 * A n ≤ 3 * A (n+1) := by
        unfold A; rw [Nat.succ_mul n,← Nat.add_assoc]
        exact growth H C sp _ (by omega) pos ok
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm _ 4,Nat.mul_assoc,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left 4 (ih (by omega)))
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ g1
  let d := (7*m+1)/2
  have steps := hsteps d (by unfold d;omega)
  have z : A 0 = cnt P (below T R B g) := by simp [A]
  have up : A d ≤ P.length := cnt_max _ _
  rw [← z]
  have a := Nat.mul_le_mul_left (30^m) (Nat.le_trans steps (Nat.mul_le_mul_left _ up))
  have b' : 30^m * 3^d ≤ 11^m * 4^d := ratio m
  have b'' := Nat.mul_le_mul_right P.length b'
  rw [Nat.mul_left_comm (30^m) (4^d), ←Nat.mul_assoc (30^m) (3^d)] at a
  rw [Nat.mul_comm (11^m),Nat.mul_assoc (4^d)] at b''
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a b'') (Nat.pow_pos (by decide))

theorem few {b m k g : Nat} {T U : List α} {R : List β} {B : β → α → Prop}
    {P : List (α → α)} (sp : Space P) (H : Family R B m) (C : Cut T U)
    (hm : 9 ≤ m) (hb : 64*m*m ≤ b) (hk : 0 < k) (hk' : k < m)
    (ht : T.length*m ≤ k*b) (ht' : k*b ≤ T.length*m+2*(m*m)) (h : T.length+U.length=b)
    (hg : 2*g ≤ k*b+5*m) (hG : m*b ≤ 2*R.length+3*(m*m)) :
    2^m * cnt P (below T R B g) < P.length := by
  have upper := tail sp H C hm hb hk hk' ht ht' h hg hG
  have lt : 22^m < 30^m := by
    cases m with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ,Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 22≤30) j))
        (Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide)))
  rw [show 22=2*11 by decide,Nat.mul_pow,Nat.mul_comm] at lt
  apply Nat.lt_of_mul_lt_mul_left (a:=30^m)
  rw [Nat.mul_left_comm]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ upper)
  rw [← Nat.mul_assoc,Nat.mul_comm (2^m)]
  exact Nat.mul_lt_mul_of_pos_right lt sp.pos

theorem simultaneous {P : List (α → α)} {rows : List β} {m : Nat}
    (sp : Space P) (hrows : ∀ r, r ∈ rows) (hlen : rows.length=m)
    (bad : (β → Prop) → (α → α) → Prop) (rare : ∀ p, 2^m * cnt P (bad p) < P.length) :
    ∃ D, bij D ∧ ∀ p, ¬bad p D := by
  obtain ⟨C,hC,full⟩ := powers rows hrows
  rw [hlen] at hC
  apply Classical.byContradiction
  intro no
  have each : ∀ D ∈ P, 1 ≤ cnt C (fun p => bad p D) := by
    intro D hd
    have e : ¬ ∀ p, ¬bad p D := fun good => no ⟨D,(sp.full D).mp hd,good⟩
    obtain ⟨p,hp⟩ := Classical.not_forall.mp e
    exact cnt_pos.mpr ⟨p,full p,Classical.byContradiction hp⟩
  have a := tot_le (f:=fun _ => 1) each
  rw [tot_const,Nat.mul_one] at a
  unfold cnt at a;rw [exchange] at a
  have upper : ∀ p ∈ C, 2^m * cnt P (bad p) + 1 ≤ P.length := fun p _ => rare p
  have b := tot_le (g:=fun _ => P.length) upper
  rw [tot_add,tot_mul,tot_const,tot_const,hC,Nat.mul_one] at b
  change P.length ≤ tot C (fun p => cnt P (bad p)) at a
  have u := Nat.mul_le_mul_left (2^m) a
  have v : 0 < 2^m := Nat.pow_pos (by decide)
  omega

#print axioms tail
#print axioms few
#print axioms simultaneous
end
end Coverage
