import any_base

/-!
v0.15 §9　倍率が基数を超えても、筆算を1問で決められる。
v0.14 の Machine, run, answer, EnoughByAnswer をそのまま使う。
数はすべて下位の桁から並べる。k は b^k ≥ m を満たす任意の幅。
-/

open Multiplication
namespace Arbitrary

variable {b m k : Nat}

/-- v0.14 の times から倍率の上限を外したもの。 -/
def mulMachine (b m : Nat) (hb : 0 < b) : Machine (Fin m) (Fin b) (Fin b) where
  next c d := ⟨(m * d.val + c.val) / b, by
    apply Nat.div_lt_of_lt_mul
    have h := Nat.mul_le_mul_left m d.isLt
    rw [Nat.mul_succ, Nat.mul_comm m b] at h
    have := c.isLt
    omega⟩
  out c d := ⟨(m * d.val + c.val) % b, Nat.mod_lt _ hb⟩

theorem same_as_times (hb : 0 < b) (hm : 0 < m) (h : m ≤ b) :
    mulMachine b m hb = times b m hm h := rfl

/-- v0.14 の times_correct の計算は m > b でも通用する。 -/
theorem mul_correct (hb : 0 < b) : ∀ (w : List (Fin b)) (c : Fin m),
    value (answer (mulMachine b m hb) c w) + b ^ w.length * (run (mulMachine b m hb) c w).val = m * value w + c.val
  | [], c => by simp [answer, run, value]
  | d :: w, c => by
    let A := mulMachine b m hb
    have ih := mul_correct hb w (A.next c d)
    have h1 : (A.out c d).val + b * (A.next c d).val = m * d.val + c.val := Nat.mod_add_div _ _
    change (A.out c d).val + b * value (answer A (A.next c d) w) +
      b ^ (w.length + 1) * (run A (A.next c d) w).val = m * (d.val + b * value w) + c.val
    have h3 := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add] at h3
    rw [Nat.pow_succ, Nat.mul_comm (b ^ w.length) b, Nat.mul_assoc, Nat.mul_add, ← Nat.mul_left_comm b m (value w)]
    dsimp only [A] at *
    omega

theorem value_lt : ∀ w : List (Fin b), value w < b ^ w.length
  | [] => by simp [value]
  | d::w => by
    have h := Nat.mul_le_mul_left b (value_lt w)
    rw [Nat.mul_succ] at h
    rw [value, List.length_cons, Nat.pow_succ, Nat.mul_comm _ b]
    have := d.isLt
    omega

theorem run_div (hb : 0 < b) (w : List (Fin b)) (c : Fin m) :
    (run (mulMachine b m hb) c w).val = (m * value w + c.val) / (b ^ w.length) := by
  have h := mul_correct hb w c
  have hv := value_lt (answer (mulMachine b m hb) c w)
  rw [answer_length] at hv
  rw [Nat.mul_comm (b^w.length)] at h
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

/-- 長さ k の基数 b 表現。 -/
def expand (b : Nat) (hb : 0 < b) : Nat → Nat → List (Fin b)
  | 0, _ => []
  | n+1, x => ⟨x%b, Nat.mod_lt _ hb⟩ :: expand b hb n (x/b)

theorem expand_length (hb : 0 < b) : ∀ n x, (expand b hb n x).length = n
  | 0, _ => rfl
  | n+1, x => by simp [expand, expand_length hb n]

theorem expand_value (hb : 0 < b) : ∀ n x, x < b^n → value (expand b hb n x) = x
  | 0, x, h => by simp at h; simp [expand, value, h]
  | n+1, x, h => by
    rw [Nat.pow_succ] at h
    rw [expand, value, expand_value hb n (x/b) ((Nat.div_lt_iff_lt_mul hb).mpr h)]
    exact Nat.mod_add_div _ _

def zeroes (b : Nat) (hb : 0 < b) (k : Nat) : List (Fin b) := List.replicate k ⟨0,hb⟩

theorem zeroes_value (hb : 0 < b) : ∀ k, value (zeroes b hb k) = 0
  | 0 => rfl
  | k+1 => by
    change 0 + b * value (zeroes b hb k) = 0
    simp [zeroes_value hb k]

theorem zeroes_read (hb : 0 < b) (hk : m ≤ b^k) (r : Fin m) :
    value (answer (mulMachine b m hb) r (zeroes b hb k)) = r.val ∧
    (run (mulMachine b m hb) r (zeroes b hb k)).val = 0 := by
  have h := mul_correct hb (zeroes b hb k) r
  have hr : (run (mulMachine b m hb) r (zeroes b hb k)).val = 0 := by
    rw [run_div, zeroes_value, Nat.mul_zero, Nat.zero_add]
    have hl : (zeroes b hb k).length = k := List.length_replicate ..
    rw [hl]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le r.isLt hk)
  rw [hr, Nat.mul_zero, Nat.add_zero, zeroes_value, Nat.mul_zero, Nat.zero_add] at h
  exact ⟨h, hr⟩

def reachWord (hb : 0 < b) (m k : Nat) (r : Fin m) : List (Fin b) :=
  expand b hb k ((r.val * b^k + m - 1) / m)

theorem reached (hb : 0 < b) (hm : 0 < m) (hk : m ≤ b^k) (r : Fin m) :
    run (mulMachine b m hb) ⟨0,hm⟩ (reachWord hb m k r) = r := by
  let n := r.val * b^k + m - 1
  have h1 := Nat.mod_add_div n m
  have h2 := Nat.mod_lt n hm
  have h3 := Nat.mul_le_mul_right (b^k) r.isLt
  rw [Nat.succ_mul] at h3
  have h4 : m * (n/m) < (r.val+1) * b^k := by
    rw [Nat.succ_mul]
    unfold n at *
    omega
  have h5 : n/m < b^k := by
    apply Nat.lt_of_mul_lt_mul_left
    exact Nat.lt_of_lt_of_le h4 (Nat.mul_le_mul_right _ r.isLt)
  have lo : r.val * b^k ≤ m * (n/m) := by unfold n at *; omega
  apply Fin.ext
  rw [run_div, reachWord, expand_length, expand_value hb k _ h5]
  exact Nat.div_eq_of_lt_le lo h4

theorem onto_next (hb : 0 < b) (hm : 0 < m) (t : Fin m) :
    ∃ r p, (mulMachine b m hb).next r p = t := by
  have hd : t.val * b / m < b := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right t.isLt hb)
  refine ⟨⟨t.val * b % m, Nat.mod_lt _ hm⟩, ⟨t.val * b / m, hd⟩, ?_⟩
  apply Fin.ext
  change (m * (t.val * b / m) + t.val * b % m) / b = t.val
  rw [Nat.add_comm, Nat.mod_add_div]
  exact Nat.div_eq_of_lt_le (Nat.le_refl _) (by rw [Nat.succ_mul]; omega)

theorem commute_zeroes (hb : 0 < b) : ∀ k, (⟨0,hb⟩ : Fin b) :: zeroes b hb k =
    zeroes b hb k ++ [⟨0,hb⟩]
  | 0 => rfl
  | k+1 => by
    exact congrArg (List.cons ⟨0,hb⟩) (commute_zeroes hb k)

/-- 必要なのは、記憶を区別して初期状態に戻す語 Z と、各記憶に到達する語 W。 -/
structure Plan (A : Machine (Fin m) (Fin b) (Fin b)) where
  start : Fin m
  Z : List (Fin b)
  p0 : Fin b
  W : Fin m → List (Fin b)
  read : ∀ r s, answer A r Z = answer A s Z → r = s
  reset : ∀ r, run A r Z = start
  reach : ∀ r, run A start (W r) = r
  incoming : ∀ t, ∃ r p, A.next r p = t
  commute : p0 :: Z = Z ++ [p0]

def mulPlan (hb : 0 < b) (hm : 0 < m) (hk : m ≤ b^k) : Plan (mulMachine b m hb) where
  start := ⟨0,hm⟩
  Z := zeroes b hb k
  p0 := ⟨0,hb⟩
  W := reachWord hb m k
  read r s h := Fin.ext (by
    rw [← (zeroes_read hb hk r).1, h, (zeroes_read hb hk s).1])
  reset r := Fin.ext (zeroes_read hb hk r).2
  reach := reached hb hm hk
  incoming := onto_next hb hm
  commute := commute_zeroes hb k

section
variable {A M : Machine (Fin m) (Fin b) (Fin b)}

theorem split_answer {s t : Fin m} {u v : List (Fin b)}
    (h : answer M s (u ++ v) = answer A t (u ++ v)) :
    answer M s u = answer A t u ∧ answer M (run M s u) v = answer A (run A t u) v := by
  rw [answer_append, answer_append] at h
  exact List.append_inj h (by simp [answer_length])

theorem onto_finite (f : Fin m → Fin m) (hinj : ∀ r s, f r = f s → r = s)
    (s : Fin m) : ∃ r, f r = s := by
  obtain ⟨r, _, h⟩ := surjective_of_injective (digits m) (digits_nodup m) f
    (fun _ _ => mem_digits _ _) (fun r _ s _ => hinj r s) s (mem_digits _ s)
  exact ⟨r,h⟩

/-- 本物の全記憶について Z の応答を再現できれば、候補でも Z は単射になる。 -/
theorem Plan.transfer (P : Plan A)
    (matchZ : ∀ r, ∃ s, answer M s P.Z = answer A r P.Z) :
    ∀ s t, answer M s P.Z = answer M t P.Z → s = t := by
  let f := fun r => Classical.choose (matchZ r)
  have hf : ∀ r, answer M (f r) P.Z = answer A r P.Z := fun r => Classical.choose_spec (matchZ r)
  have hi : ∀ r s, f r = f s → r = s := by
    intro r s h
    exact P.read r s (by rw [← hf r, h, hf s])
  intro s t
  obtain ⟨r, rfl⟩ := onto_finite f hi s
  obtain ⟨u, rfl⟩ := onto_finite f hi t
  rw [hf, hf]
  exact fun h => congrArg f (P.read r u h)

def Plan.block (P : Plan A) (x : Fin m × Fin b) : List (Fin b) :=
  P.W x.1 ++ x.2 :: (P.Z ++ P.Z)

def Plan.word (P : Plan A) : List (Fin b) :=
  (P.Z ++ P.Z) ++ (product (digits m) (digits b)).bind P.block

/-- 各場面の直前に Z を読んでおり、そこから先のブロックの答えが一致する。 -/
theorem Plan.extract (P : Plan A) (L : List (Fin m × Fin b)) (s : Fin m)
    (h : answer M (run M s P.Z) (L.bind P.block) = answer A P.start (L.bind P.block)) :
    ∀ x ∈ L, ∃ c, answer M (run M c P.Z) (P.block x) = answer A P.start (P.block x) := by
  induction L generalizing s with
  | nil => simp
  | cons y ys ih =>
    change answer M _ (P.block y ++ ys.bind P.block) = answer A _ (P.block y ++ ys.bind P.block) at h
    obtain ⟨h1,h2⟩ := split_answer h
    intro x hx
    rcases List.mem_cons.mp hx with he | he
    · subst x; exact ⟨s,h1⟩
    · simp only [Plan.block, run_append, run, Plan.reset] at h2
      exact ih _ h2 x he

/-- 読んだ状態の名前を Z で合わせると、一手先の出力と名前がすべて決まる。 -/
theorem Plan.enough (P : Plan A) : EnoughByAnswer A P.start P.word := by
  intro M h
  obtain ⟨hzz,hrest⟩ := split_answer h
  have h0 := (split_answer hzz).1
  rw [run_append, run_append, P.reset] at hrest
  have each : ∀ r p, ∃ c, answer M (run M c P.Z) (P.block (r,p)) =
                        answer A P.start (P.block (r,p)) := by
    intro r p
    exact P.extract _ _ hrest _ (mem_product.mpr ⟨mem_digits _ _,mem_digits _ _⟩)
  have hall : ∀ t, ∃ s, answer M s (P.Z ++ P.Z) = answer A t (P.Z ++ P.Z) := by
    intro t
    obtain ⟨r,p,rfl⟩ := P.incoming t
    obtain ⟨c,hc⟩ := each r p
    have hh := (split_answer hc).2
    simp only [P.reach, answer_cons, List.cons.injEq] at hh
    exact ⟨_,hh.2⟩
  have hi := P.transfer (M := M) (fun r =>
    let ⟨s,hs⟩ := hall r
    ⟨s,(split_answer hs).1⟩)
  have hmreset : ∀ s, run M s P.Z = P.start := by
    let f := fun r => Classical.choose (hall r)
    have hf : ∀ r, answer M (f r) (P.Z ++ P.Z) = answer A r (P.Z ++ P.Z) :=
      fun r => Classical.choose_spec (hall r)
    have inj : ∀ r t, f r = f t → r = t := by
      intro r t he
      have hr := (split_answer (hf r)).1
      have ht := (split_answer (hf t)).1
      exact P.read r t (by rw [← hr, he, ht])
    intro s
    obtain ⟨r,rfl⟩ := onto_finite f inj s
    have hr := (split_answer (hf r)).2
    exact hi _ _ (by rw [hr,P.reset,h0])
  have afterW : ∀ r p, answer M (run M P.start (P.W r)) (p :: (P.Z ++ P.Z)) =
                     answer A r (p :: (P.Z ++ P.Z)) := by
    intro r p
    obtain ⟨c,hc⟩ := each r p
    rw [hmreset] at hc
    have hh := (split_answer hc).2
    rw [P.reach] at hh
    exact hh
  have named : ∀ r, answer M (run M P.start (P.W r)) P.Z = answer A r P.Z := by
    intro r
    have hq := afterW r P.p0
    have commute : P.p0 :: (P.Z ++ P.Z) = P.Z ++ (P.p0 :: P.Z) := by
      change (P.p0 :: P.Z) ++ P.Z = _
      rw [P.commute,List.append_assoc,← P.commute]; rfl
    rw [commute] at hq
    exact (split_answer hq).1
  have sim : ∀ (v : List (Fin b)) (s r : Fin m), answer M s P.Z = answer A r P.Z →
      answer M s v = answer A r v := by
    intro v
    induction v with
    | nil => intros; rfl
    | cons p v ih =>
      intro s r hs
      have he := hi s _ (hs.trans (named r).symm)
      subst s
      have hq := afterW r p
      rw [answer_cons,answer_cons,List.cons.injEq] at hq ⊢
      exact ⟨hq.1,ih _ _ (split_answer hq.2).1⟩
  exact fun v => sim v _ _ h0

theorem Plan.length (P : Plan A) (hz : P.Z.length = k) (hw : ∀ r, (P.W r).length = k) :
    P.word.length = m*b*(3*k+1) + 2*k := by
  have aux : ∀ L : List (Fin m × Fin b), (L.bind P.block).length = L.length * (3*k+1) := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      change (P.block x ++ xs.bind P.block).length = _
      rw [List.length_append,ih,List.length_cons,Nat.succ_mul xs.length]
      simp only [Plan.block,List.length_append,hw,List.length_cons,hz]
      omega
  rw [Plan.word,List.length_append,List.length_append,hz,aux,product_length,digits_length,digits_length]
  omega

end

/-- 実際に生成した語の長さと識別性。 -/
theorem arbitrary_upper (hb : 0 < b) (hm : 0 < m) (hk : m ≤ b^k) :
    (mulPlan hb hm hk).word.length = m*b*(3*k+1) + 2*k ∧
    EnoughByAnswer (mulMachine b m hb) ⟨0,hm⟩ (mulPlan hb hm hk).word := by
  refine ⟨(mulPlan hb hm hk).length ?_ ?_, (mulPlan hb hm hk).enough⟩
  · exact List.length_replicate ..
  · exact fun r => expand_length hb k _

theorem wide_enough (hb : 2 ≤ b) : ∀ n, n < b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := Nat.mul_le_mul_left (b^n) hb
    rw [Nat.pow_succ, Nat.mul_two] at *
    omega

/-!
下界。本文では各記憶に入る場面数を用いる。
ここでは、ある数字を読んでも記憶が変わらない状態の個数を使う。
1か所の遷移先を選んで書き換えると、この個数がちょうど1変わる。
-/
section
variable {A M : Machine (Fin m) (Fin b) (Fin b)}

/-- 全入力で一致すれば、W の後の対応は記憶の単射であり、遷移を保つ。 -/
theorem Plan.conjugate (P : Plan A)
    (hall : ∀ w, answer M P.start w = answer A P.start w) :
    ∃ f : Fin m → Fin m, (∀ r t, f r = f t → r = t) ∧
      ∀ r p, M.next (f r) p = f (A.next r p) := by
  let f := fun r => run M P.start (P.W r)
  have h : ∀ r, answer M (f r) P.Z = answer A r P.Z := by
    intro r
    have hw := (split_answer (hall (P.W r ++ P.Z))).2
    rw [P.reach] at hw
    exact hw
  have hi := P.transfer (M := M) (fun r => ⟨f r,h r⟩)
  refine ⟨f,?_,?_⟩
  · intro r t he
    apply P.read r t
    rw [← h r,he,h]
  · intro r p
    have hw := (split_answer (hall (P.W r ++ p :: P.Z))).2
    rw [P.reach,answer_cons,answer_cons,List.cons.injEq] at hw
    exact hi _ _ (hw.2.trans (h _).symm)

/-- 有限集合の単射が部分集合を保つなら、その部分集合の上で全射になる。 -/
theorem onto_part (f : Fin m → Fin m) (hi : ∀ r t, f r = f t → r = t)
    (C : Fin m → Prop) (hc : ∀ r, C r → C (f r)) (x : Fin m) (hx : C x) :
    ∃ r, C r ∧ f r = x := by
  letI := Classical.propDecidable
  let L := (digits m).filter (fun s => decide (C s))
  have hn : L.Nodup := List.Pairwise.filter _ (digits_nodup m)
  have hem : ∀ r, r ∈ L ↔ C r := by
    intro r
    simp [L,List.mem_filter,mem_digits]
  obtain ⟨r,hr,he⟩ := surjective_of_injective L hn f
    (fun s hs => (hem _).mpr (hc _ ((hem _).mp hs)))
    (fun a _ b _ => hi a b) x ((hem _).mpr hx)
  exact ⟨r,(hem _).mp hr,he⟩

/-- 固定点を1つ増減する変更なら、変更後の機械と全入力で一致することはない。 -/
theorem Plan.changed (P : Plan A) (c : Fin m) (p : Fin b) (r : Fin m)
    (toggle : r = c ↔ A.next c p ≠ c)
    (hall : ∀ w, answer (changeNext A c p r) P.start w = answer A P.start w) : False := by
  let B := changeNext A c p r
  obtain ⟨f,hi,hf⟩ := P.conjugate hall
  let C := fun x => (A.next x p = x ↔ A.next c p = c)
  have match_fixed : ∀ x, B.next (f x) p = f x ↔ A.next x p = x := by
    intro x
    rw [show B.next (f x) p = f (A.next x p) from hf x p]
    exact ⟨hi _ _,congrArg f⟩
  have miss : ∀ x, C x → f x ≠ c := by
    intro x hx he
    have h := (match_fixed x).trans hx
    rw [he] at h
    have hcr : B.next c p = r := by simp [B,changeNext]
    rw [hcr] at h
    by_cases hcc : A.next c p = c
    · exact toggle.mp (h.mpr hcc) hcc
    · exact hcc (h.mp (toggle.mpr hcc))
  have closed : ∀ x, C x → C (f x) := by
    intro x hx
    have h := (match_fixed x).trans hx
    have hfx : B.next (f x) p = A.next (f x) p := by simp [B,changeNext,miss x hx]
    rw [hfx] at h
    exact h
  obtain ⟨x,hx,hxc⟩ := onto_part f hi C closed c Iff.rfl
  exact miss x hx hxc

theorem Plan.cover (P : Plan A) (hm : 2 ≤ m) {w : List (Fin b)}
    (hw : EnoughByAnswer A P.start w) (x : Fin m × Fin b) :
    x ∈ (trans A P.start w).map Prod.fst := by
  obtain ⟨c,p⟩ := x
  apply Classical.byContradiction
  intro hn
  have habsent : ∀ e ∈ trans A P.start w, e.1 ≠ (c,p) := by
    intro e he h
    exact hn (List.mem_map.mpr ⟨e,he,h⟩)
  obtain ⟨other,hne⟩ := exists_ne (digits m) (digits_nodup m) (by rwa [digits_length]) c
  let r := if A.next c p = c then other else c
  have toggle : r = c ↔ A.next c p ≠ c := by
    by_cases h : A.next c p = c <;> simp [r,h,hne]
  exact P.changed c p r toggle (hw _ (changeNext_answer A c p r w P.start habsent))

theorem Plan.lower (P : Plan A) (hb : 0 < b) (hm : 2 ≤ m)
    {w : List (Fin b)} (hw : EnoughByAnswer A P.start w) :
    m*b + 1 ≤ w.length := by
  have h := length_le_of_subset (product (digits m) (digits b)) ((trans A P.start w).map Prod.fst)
    (product_nodup (digits_nodup m) (digits_nodup b)) (fun x _ => P.cover hm hw x)
  rw [product_length,digits_length,digits_length,List.length_map,trans_length] at h
  have hp := Nat.mul_pos (show 0 < m by omega) hb
  omega

end

theorem arbitrary_lower (hb : 2 ≤ b) (hm : 2 ≤ m)
    (w : List (Fin b)) (hw : EnoughByAnswer (mulMachine b m (by omega)) ⟨0,by omega⟩ w) :
    m*b+1 ≤ w.length :=
  (mulPlan (b := b) (m := m) (by omega) (by omega) (Nat.le_of_lt (wide_enough hb m))).lower
    (by omega) hm hw

/-- 長さがある上限以下の例があれば、最短のものも存在する。 -/
theorem shortest_exists {Q : Type} (E : List Q → Prop) (n : Nat) (h : ∃ w, w.length = n ∧ E w) :
    ∃ l, Shortest E l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hex : ∃ w, E w ∧ w.length < n
    · obtain ⟨w,hw,hl⟩ := hex
      exact ih w.length hl ⟨w,rfl,hw⟩
    · refine ⟨n,?_,h⟩
      intro w hw
      exact Nat.le_of_not_gt (fun hlt => hex ⟨w,hw,hlt⟩)

/-- §9 の定理。最短桁数が存在し、全ての許容幅 k について上下界が成立する。
    したがって b^k ≥ m となる最小の k でも成立する。 -/
theorem arbitrary_bounds (hb : 2 ≤ b) (hm : 2 ≤ m) :
    ∃ L, Shortest (EnoughByAnswer (mulMachine b m (by omega)) ⟨0,by omega⟩) L ∧
      m*b+1 ≤ L ∧ ∀ k : Nat, m ≤ b^k → L ≤ m*b*(3*k+1)+2*k := by
  have hb0 : 0 < b := by omega
  have hm0 : 0 < m := by omega
  let E := EnoughByAnswer (mulMachine b m hb0) (⟨0,hm0⟩ : Fin m)
  have hu := arbitrary_upper hb0 hm0 (Nat.le_of_lt (wide_enough hb m))
  obtain ⟨L,hL⟩ := shortest_exists E _ ⟨_,hu⟩
  refine ⟨L,hL,?_,?_⟩
  · obtain ⟨w,hw,he⟩ := hL.2
    rw [← hw]
    exact arbitrary_lower hb hm w he
  · intro k hk
    obtain ⟨hlen,hword⟩ := arbitrary_upper hb0 hm0 hk
    rw [← hlen]
    exact hL.1 _ hword

#print axioms same_as_times
#print axioms mul_correct
#print axioms arbitrary_upper
#print axioms arbitrary_lower
#print axioms arbitrary_bounds

end Arbitrary
