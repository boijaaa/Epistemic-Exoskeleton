/-
  例題1問で、筆算が全部決まるには何桁要るか

  ■ 約束(v0.6 の exact と同じ)
     学ぶ人は、右端の桁から同じ規則で1桁ずつ進むことと、次の桁へ渡す記憶が1ビットで、始めは 0 だということを知っている。
     どの記憶でどの数字を見たら、何を書いて何を渡すのかは知らない。それを例題1問だけから決める。

  ■ 証明していること(b 進。b は2以上の全部)
  1. addition_with_working     足し算は、途中式つきなら 2b² 桁より短い例題では足りず、ちょうど 2b² 桁で足りる例題がある
  2. addition_answer_only      答えだけなら 3b² 桁より短い例題では足りず、ちょうど 3b² 桁で足りる例題がある
  3. addition_answer_only_any  読む向きを知らなくても、3b² 桁のまま
  4. subtraction_both          引き算も同じ
     subtraction_answer_only_any
                               引き算も、読む向きを知らなくても 3b² 桁のまま
  5. doubling_both             2倍は、1桁の問題が b 種類しかないので、2b 桁と 3b 桁
  6. decimal                   10進の足し算は、200桁と300桁
  7. binary_example            README の2進12桁の例題は、答えだけで足りる
  8. addition_correct、subtraction_correct、doubling_correct
                               ここで定義した筆算が、本当の足し算、引き算、2倍になっていること

  ■ 証明していないこと
     最短の例題の数(README に手の説明を書いた)。
     記憶が3種類以上要る筆算(10進の×3など)は、multiplication.lean で証明した。

  ■ 確かめ方
       lean one_example.lean
     Lean 4.13.0。外部パッケージなし。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1節の定義、6節の value、addition、subtraction、doubling、7節の定理の文。
-/

namespace OneExample

/-! ## 1 定義 -/

/-- 1桁ずつ読む筆算。`P` は1桁ぶんの問題(足し算なら上下の数字の組)、`D` は答えの1桁。
    記憶は1ビットで、足し算なら繰り上がりにあたる。 -/
structure Machine (P D : Type) where
  next : Bool → P → Bool
  out  : Bool → P → D

/-- 問題を読み終えたときの記憶 -/
def run {P D : Type} (M : Machine P D) : Bool → List P → Bool
  | s, [] => s
  | s, p :: w => run M (M.next s p) w

/-- 答え。読んだ順に並べる(足し算なら右端の桁から) -/
def answer {P D : Type} (M : Machine P D) : Bool → List P → List D
  | _, [] => []
  | s, p :: w => M.out s p :: answer M (M.next s p) w

/-- 途中式。各桁が次の桁へ渡す記憶(足し算なら繰り上がり)。最後の桁の外へ出る分も含む -/
def working {P D : Type} (M : Machine P D) : Bool → List P → List Bool
  | _, [] => []
  | s, p :: w => M.next s p :: working M (M.next s p) w

/-- 例題 `w` を途中式つきで見せれば足りる:
    `w` で答えも途中式も `A` と同じになる筆算は、どの問題でも `A` と同じ答えを出す。
    記憶は `false`(繰り上がりなし)から始める。 -/
def EnoughWithWorking {P D : Type} (A : Machine P D) (w : List P) : Prop :=
  ∀ M : Machine P D, answer M false w = answer A false w → working M false w = working A false w →
    ∀ v, answer M false v = answer A false v

/-- 例題 `w` は答えだけ見せれば足りる:
    `w` で `A` と同じ答えを出す筆算は、どの問題でも `A` と同じ答えを出す。 -/
def EnoughByAnswer {P D : Type} (A : Machine P D) (w : List P) : Prop :=
  ∀ M : Machine P D, answer M false w = answer A false w →
    ∀ v, answer M false v = answer A false v

/-- 読む向きを知らなくても、例題 `w` は答えだけ見せれば足りる:
    右から読む筆算でも、左から読む筆算でも、`w` で答えが合えば、どの問題でも `A` と同じ答えを出す。 -/
def EnoughByAnswerAnyDirection {P D : Type} (A : Machine P D) (w : List P) : Prop :=
  EnoughByAnswer A w ∧
  ∀ M : Machine P D, (answer M false w.reverse).reverse = answer A false w →
    ∀ v, (answer M false v.reverse).reverse = answer A false v

/-! ## 2 並びの道具 -/

theorem run_append {P D : Type} (M : Machine P D) (u v : List P) (s : Bool) :
    run M s (u ++ v) = run M (run M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih => simp [run, ih]

theorem answer_append {P D : Type} (M : Machine P D) (u v : List P) (s : Bool) :
    answer M s (u ++ v) = answer M s u ++ answer M (run M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih => simp [run, answer, ih]

theorem answer_length {P D : Type} (M : Machine P D) (w : List P) (s : Bool) :
    (answer M s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons p u ih => simp [answer, ih]

theorem answer_cons {P D : Type} (M : Machine P D) (s : Bool) (p : P) (w : List P) :
    answer M s (p :: w) = M.out s p :: answer M (M.next s p) w := rfl

/-- 同じ答えなら、途中のどの桁でも答えが同じ -/
theorem out_at {P D : Type} {A M : Machine P D} {w u v : List P} {p : P}
    (h : answer M false w = answer A false w) (hw : w = u ++ p :: v) :
    M.out (run M false u) p = A.out (run A false u) p := by
  subst hw
  rw [answer_append, answer_append] at h
  have h2 := (List.append_inj h (by simp [answer_length])).2
  simp [answer] at h2
  exact h2.1

/-- どの記憶でもどの1桁でも同じ動きなら、答えはいつも同じ -/
theorem answer_eq_of_same {P D : Type} {A M : Machine P D}
    (hn : ∀ s p, M.next s p = A.next s p) (ho : ∀ s p, M.out s p = A.out s p) :
    ∀ v s, answer M s v = answer A s v := by
  intro v
  induction v with
  | nil => intro s; rfl
  | cons p v ih => intro s; simp [answer, hn, ho, ih]

/-- 重なりのない並びが別の並びに含まれるなら、長さはそれ以下 -/
theorem length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L S : List α), L.Nodup → (∀ x ∈ L, x ∈ S) → L.length ≤ S.length := by
  intro L
  induction L with
  | nil => intro S _ _; simp
  | cons x L ih =>
    intro S hn hs
    have hx : x ∈ S := hs x (List.mem_cons_self x L)
    have hn' := List.nodup_cons.mp hn
    have h1 : ∀ y ∈ L, y ∈ S.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro h; subst h; exact hn'.1 hy
      exact (List.mem_erase_of_ne hne).mpr (hs y (List.mem_cons_of_mem x hy))
    have h2 := ih (S.erase x) hn'.2 h1
    have h3 := List.length_erase_of_mem hx
    have h4 : 0 < S.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

/-! ## 3 仮定をまとめたもの -/

/-- 足し算に似た筆算。`L` は1桁ぶんの問題をもれなく重なりなく並べたもの。
    * differ: 同じ1桁の問題でも、記憶が違えば答えが違う
    * zero: 記憶を `false` に戻す問題(足し算なら 0+0)
    * compl: `false` から動く問題と、`true` から戻る問題を対にする(足し算なら各桁を最大の数字から引く) -/
structure CarryLike {P D : Type} (A : Machine P D) (L : List P) (zero : P) (compl : P → P) : Prop where
  nodup : L.Nodup
  all : ∀ p, p ∈ L
  differ : ∀ p, A.out false p ≠ A.out true p
  zero_stay : A.next false zero = false
  zero_back : A.next true zero = false
  compl_compl : ∀ p, compl (compl p) = p
  compl_next : ∀ p, A.next true (compl p) = !A.next false p

section
variable {P D : Type} {A : Machine P D} {L : List P} {zero : P} {compl : P → P}

theorem CarryLike.top_stay (h : CarryLike A L zero compl) : A.next true (compl zero) = true := by
  rw [h.compl_next, h.zero_stay]; rfl

theorem CarryLike.top_go (h : CarryLike A L zero compl) : A.next false (compl zero) = true := by
  have h1 := h.compl_next (compl zero)
  rw [h.compl_compl, h.zero_back] at h1
  cases h2 : A.next false (compl zero) with
  | true => rfl
  | false => rw [h2] at h1; simp at h1

theorem CarryLike.top_ne_zero (h : CarryLike A L zero compl) : compl zero ≠ zero := by
  intro h1
  have h2 := h.top_go
  rw [h1, h.zero_stay] at h2
  simp at h2

/-! ## 4 これより短くはできない -/

/-- 最後の桁を除く各桁の「(読む前の記憶, 1桁の問題), 次の1桁の問題」 -/
def trans (A : Machine P D) : Bool → List P → List ((Bool × P) × P)
  | _, [] => []
  | _, [_] => []
  | c, p :: q :: w => ((c, p), q) :: trans A (A.next c p) (q :: w)

theorem trans_length (A : Machine P D) : ∀ (w : List P) (c : Bool), (trans A c w).length = w.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: w, c => by
    have := trans_length A (q :: w) (A.next c p)
    simp only [trans, List.length_cons] at *
    omega

/-- `A` の (c0, p0) で次へ渡す記憶だけを逆にした筆算 -/
def flipNext [DecidableEq P] (A : Machine P D) (c0 : Bool) (p0 : P) : Machine P D where
  next s p := if s = c0 ∧ p = p0 then !A.next s p else A.next s p
  out := A.out

theorem flipNext_answer [DecidableEq P] (A : Machine P D) (c0 : Bool) (p0 : P) :
    ∀ (w : List P) (c : Bool), (∀ e ∈ trans A c w, e.1 ≠ (c0, p0)) →
      answer (flipNext A c0 p0) c w = answer A c w
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | p :: q :: w, c, h => by
    have h1 : ¬ (c = c0 ∧ p = p0) := by
      intro h2
      apply h ((c, p), q) (by simp [trans])
      simp [h2.1, h2.2]
    have h2 : (flipNext A c0 p0).next c p = A.next c p := by simp [flipNext, h1]
    have h3 := flipNext_answer A c0 p0 (q :: w) (A.next c p)
      (fun e he => h e (by simp [trans]; right; exact he))
    rw [answer_cons (flipNext A c0 p0) c p (q :: w), answer_cons A c p (q :: w), h2, h3]
    rfl

/-- 1桁の問題ごとに、記憶の読み方を入れかえた筆算。`ε p = true` の問題では true と false を逆に読む -/
def twist [DecidableEq P] (A : Machine P D) (T : List ((Bool × P) × P)) (ε : P → Bool) : Machine P D where
  next s p := xor (A.next (xor s (ε p)) p) (T.any fun e => decide (e.1 = (xor s (ε p), p)) && ε e.2)
  out s p := A.out (xor s (ε p)) p

theorem twist_answer [DecidableEq P] (A : Machine P D) (T : List ((Bool × P) × P)) (ε : P → Bool)
    (hT : ∀ t q q', (t, q) ∈ T → (t, q') ∈ T → ε q = ε q') :
    ∀ (w : List P) (c s : Bool), (∀ e ∈ trans A c w, e ∈ T) → (∀ p ∈ w.head?, s = xor c (ε p)) →
      answer (twist A T ε) s w = answer A c w
  | [], _, _, _, _ => rfl
  | [p], c, s, _, hs => by
    have h1 : s = xor c (ε p) := hs p (by simp)
    subst h1
    simp [answer, twist]
  | p :: q :: w, c, s, hw, hs => by
    have h1 : s = xor c (ε p) := hs p (by simp)
    have hmem : ((c, p), q) ∈ T := hw _ (by simp [trans])
    have hx : xor s (ε p) = c := by subst h1; cases c <;> cases ε p <;> rfl
    have hany : (T.any fun e => decide (e.1 = (c, p)) && ε e.2) = ε q := by
      cases hq : ε q with
      | true =>
        rw [List.any_eq_true]
        exact ⟨((c, p), q), hmem, by simp [hq]⟩
      | false =>
        rw [Bool.eq_false_iff]
        intro h2
        rw [List.any_eq_true] at h2
        obtain ⟨⟨t, q'⟩, h3, h4⟩ := h2
        simp at h4
        obtain ⟨h5, h6⟩ := h4
        subst h5
        have := hT _ _ _ hmem h3
        rw [hq, h6] at this
        simp at this
    have hnext : (twist A T ε).next s p = xor (A.next c p) (ε q) := by
      simp only [twist, hx, hany]
    have hout : (twist A T ε).out s p = A.out c p := by
      simp only [twist, hx]
    have ih := twist_answer A T ε hT (q :: w) (A.next c p) (xor (A.next c p) (ε q))
      (fun e he => hw e (by simp [trans]; right; exact he)) (by intro p' hp'; simp at hp'; subst hp'; rfl)
    rw [answer_cons (twist A T ε) s p (q :: w), answer_cons A c p (q :: w), hnext, hout, ih]

/-- つながりを1つずつまとめる。`S` は出てきた種類、`R` はまとまりの代表。
    1桁進むごとに、新しい種類が1つ増えるか、まとまりが高々1つ減る -/
theorem merge {K : Type} [DecidableEq K] [DecidableEq P] (L : List P) (hL : L.Nodup) :
    ∀ T : List (K × P), ∃ (S : List K) (f : P → P) (R : List P),
      (∀ e ∈ T, e.1 ∈ S) ∧ (∀ t ∈ S, ∃ q, (t, q) ∈ T) ∧
      (∀ t q q', (t, q) ∈ T → (t, q') ∈ T → f q = f q') ∧
      R.Nodup ∧ (∀ r ∈ R, f r = r) ∧ S.length + L.length ≤ T.length + R.length := by
  intro T
  induction T with
  | nil => exact ⟨[], id, L, by simp, by simp, by simp, hL, by simp, by simp⟩
  | cons e T ih =>
    obtain ⟨t, q⟩ := e
    obtain ⟨S, f, R, h1, h2, h3, h4, h5, h6⟩ := ih
    by_cases ht : t ∈ S
    · obtain ⟨q0, hq0⟩ := h2 t ht
      by_cases huv : f q = f q0
      · refine ⟨S, f, R, ?_, ?_, ?_, h4, h5, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst he; exact ht
          · exact h1 e he
        · intro t' ht'
          obtain ⟨q', hq'⟩ := h2 t' ht'
          exact ⟨q', List.mem_cons_of_mem _ hq'⟩
        · intro t' a b ha hb
          rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
          · cases ha; cases hb; rfl
          · cases ha; rw [huv]; exact h3 _ _ _ hq0 hb
          · cases hb; rw [huv]; exact h3 _ _ _ ha hq0
          · exact h3 _ _ _ ha hb
        · simp only [List.length_cons]; omega
      · refine ⟨S, fun x => if f x = f q then f q0 else f x, R.erase (f q), ?_, ?_, ?_, h4.erase _, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with he | he
          · subst he; exact ht
          · exact h1 e he
        · intro t' ht'
          obtain ⟨q', hq'⟩ := h2 t' ht'
          exact ⟨q', List.mem_cons_of_mem _ hq'⟩
        · intro t' a b ha hb
          rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
          · cases ha; cases hb; rfl
          · cases ha
            have hb' : f b = f q0 := h3 _ _ _ hb hq0
            simp only [hb', if_true]
            split <;> rfl
          · cases hb
            have ha' : f a = f q0 := h3 _ _ _ ha hq0
            simp only [ha', if_true]
            split <;> rfl
          · have := h3 _ _ _ ha hb
            simp only [this]
        · intro r hr
          have hr' := (List.Nodup.mem_erase_iff h4).mp hr
          have hfr := h5 r hr'.2
          simp only [hfr]
          rw [if_neg hr'.1]
        · by_cases hm : f q ∈ R
          · have h7 := List.length_erase_of_mem hm
            have h8 : 0 < R.length := List.length_pos_of_mem hm
            simp only [List.length_cons]; omega
          · rw [List.erase_of_not_mem hm]
            simp only [List.length_cons]; omega
    · refine ⟨t :: S, f, R, ?_, ?_, ?_, h4, h5, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with he | he
        · subst he; exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (h1 e he)
      · intro t' ht'
        rcases List.mem_cons.mp ht' with ht' | ht'
        · subst ht'; exact ⟨q, List.mem_cons_self _ _⟩
        · obtain ⟨q', hq'⟩ := h2 t' ht'
          exact ⟨q', List.mem_cons_of_mem _ hq'⟩
      · intro t' a b ha hb
        rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
        · cases ha; cases hb; rfl
        · cases ha; exact absurd (h1 _ hb) ht
        · cases hb; exact absurd (h1 _ ha) ht
        · exact h3 _ _ _ ha hb
      · simp only [List.length_cons]; omega

/-- 答えだけで足りる例題では、どの種類も、最後でない桁に出てくる -/
theorem all_types [DecidableEq P] (h : CarryLike A L zero compl) {w : List P} (hw : EnoughByAnswer A w) :
    ∀ t : Bool × P, ∃ q, (t, q) ∈ trans A false w := by
  intro ⟨c0, p0⟩
  apply Classical.byContradiction
  intro hno
  have h1 : ∀ e ∈ trans A false w, e.1 ≠ (c0, p0) := by
    intro ⟨t, q⟩ he ht
    exact hno ⟨q, by rw [← ht]; exact he⟩
  have h2 := hw (flipNext A c0 p0) (flipNext_answer A c0 p0 w false h1)
  cases c0 with
  | false =>
    have h3 := h2 [p0, zero]
    simp [answer, flipNext] at h3
    have h4 := h.differ zero
    cases h5 : A.next false p0 <;> rw [h5] at h3 <;> simp at h3
    · exact h4 h3.symm
    · exact h4 h3
  | true =>
    have h3 := h2 [compl zero, p0, zero]
    simp [answer, flipNext, h.top_go] at h3
    have h4 := h.differ zero
    cases h5 : A.next true p0 <;> rw [h5] at h3 <;> simp at h3
    · exact h4 h3.symm
    · exact h4 h3

/-- 全種類の並び -/
def types (L : List P) : List (Bool × P) := L.map (fun p => (false, p)) ++ L.map (fun p => (true, p))

theorem types_length (L : List P) : (types L).length = 2 * L.length := by
  simp [types]; omega

theorem types_nodup (h : L.Nodup) : (types L).Nodup := by
  unfold types List.Nodup
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.Pairwise.map _ (fun a b hab h1 => hab (by simpa using h1)) h
  · exact List.Pairwise.map _ (fun a b hab h1 => hab (by simpa using h1)) h
  · intro a ha b hb hab
    simp at ha hb
    obtain ⟨p, _, rfl⟩ := ha
    obtain ⟨q, _, rfl⟩ := hb
    simp at hab

/-- 答えだけで足りる例題は、どれも 3 × (1桁の問題の種類) 桁以上ある -/
theorem answer_lower [DecidableEq P] (h : CarryLike A L zero compl) {w : List P} (hw : EnoughByAnswer A w) :
    3 * L.length ≤ w.length := by
  obtain ⟨S, f, R, h1, _, h3, h4, h5, h6⟩ := merge L h.nodup (trans A false w)
  have hall := all_types h hw
  have hS : 2 * L.length ≤ S.length := by
    rw [← types_length]
    apply length_le_of_subset _ _ (types_nodup h.nodup)
    intro t _
    obtain ⟨q, hq⟩ := hall t
    exact h1 _ hq
  have hR : R.length ≤ 1 := by
    match R, h4, h5 with
    | [], _, _ => simp
    | [_], _, _ => simp
    | r1 :: r2 :: R', h4, h5 =>
      exfalso
      have hne : r1 ≠ r2 := by
        intro he
        have := (List.nodup_cons.mp h4).1
        rw [he] at this
        exact this (List.mem_cons_self _ _)
      match w, hw, hall, h3 with
      | [], _, hall, _ =>
        obtain ⟨q, hq⟩ := hall (false, zero)
        simp [trans] at hq
      | p0 :: w', hw, _, h3 =>
        let ε : P → Bool := fun x => xor (decide (f x = r1)) (decide (f p0 = r1))
        have hε : ∀ t q q', (t, q) ∈ trans A false (p0 :: w') → (t, q') ∈ trans A false (p0 :: w') → ε q = ε q' := by
          intro t q q' ha hb
          simp only [ε, h3 t q q' ha hb]
        have h7 := hw (twist A (trans A false (p0 :: w')) ε)
          (twist_answer A _ ε hε (p0 :: w') false false (fun e he => he) (by
            intro p hp
            simp at hp
            subst hp
            simp [ε]))
        have h8 : ∃ r, ε r = true := by
          have hr1 : f r1 = r1 := h5 r1 (List.mem_cons_self _ _)
          have hr2 : f r2 = r2 := h5 r2 (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          cases hc : decide (f p0 = r1) with
          | false => exact ⟨r1, by simp only [ε, hc, hr1]; simp⟩
          | true => exact ⟨r2, by simp only [ε, hc, hr2]; simp [Ne.symm hne]⟩
        obtain ⟨r, hr⟩ := h8
        have h9 := h7 [r]
        simp [answer, twist, hr] at h9
        exact h.differ r h9.symm
  have hT := trans_length A w false
  have hpos : 0 < w.length := by
    match w, hall with
    | [], hall =>
      obtain ⟨q, hq⟩ := hall (false, zero)
      simp [trans] at hq
    | _ :: _, _ => simp
  omega

/-- 各桁の「(読む前の記憶, 1桁の問題)」 -/
def visits (A : Machine P D) : Bool → List P → List (Bool × P)
  | _, [] => []
  | c, p :: w => (c, p) :: visits A (A.next c p) w

theorem visits_length (A : Machine P D) : ∀ (w : List P) (c : Bool), (visits A c w).length = w.length
  | [], _ => rfl
  | p :: w, c => by simp [visits, visits_length A w]

/-- `A` の (c0, p0) で書く答えだけを変えた筆算 -/
def wrongOut [DecidableEq P] (A : Machine P D) (c0 : Bool) (p0 : P) : Machine P D where
  next := A.next
  out s p := if s = c0 ∧ p = p0 then A.out (!s) p else A.out s p

theorem wrongOut_same [DecidableEq P] (A : Machine P D) (c0 : Bool) (p0 : P) :
    ∀ (w : List P) (c : Bool), (c0, p0) ∉ visits A c w →
      answer (wrongOut A c0 p0) c w = answer A c w ∧ working (wrongOut A c0 p0) c w = working A c w
  | [], _, _ => ⟨rfl, rfl⟩
  | p :: w, c, h => by
    simp [visits] at h
    have h1 : ¬ (c = c0 ∧ p = p0) := fun h2 => h.1 h2.1.symm h2.2.symm
    have h2 := wrongOut_same A c0 p0 w (A.next c p) h.2
    constructor
    · show (wrongOut A c0 p0).out c p :: answer (wrongOut A c0 p0) (A.next c p) w = _
      rw [h2.1]
      simp [wrongOut, h1, answer]
    · show A.next c p :: working (wrongOut A c0 p0) (A.next c p) w = _
      rw [h2.2]
      rfl

/-- 途中式つきで足りる例題は、どれも 2 × (1桁の問題の種類) 桁以上ある -/
theorem working_lower [DecidableEq P] (h : CarryLike A L zero compl) {w : List P} (hw : EnoughWithWorking A w) :
    2 * L.length ≤ w.length := by
  rw [← types_length, ← visits_length A w false]
  apply length_le_of_subset _ _ (types_nodup h.nodup)
  intro ⟨c0, p0⟩ _
  apply Classical.byContradiction
  intro hno
  have h1 := wrongOut_same A c0 p0 w false hno
  have h2 := hw _ h1.1 h1.2
  cases c0 with
  | false =>
    have h3 := h2 [p0]
    simp [answer, wrongOut] at h3
    exact h.differ p0 h3.symm
  | true =>
    have h3 := h2 [compl zero, p0]
    simp [answer, wrongOut, h.top_go] at h3
    exact h.differ p0 h3

/-! ## 5 ちょうどその長さで足りる例題を作る -/

/-- つなぎ方の条件。どの `p` も、記憶が `false` のときの `z` のすぐ次に出てくるなら、答えだけで足りる -/
theorem star_enough {w : List P} {z : P}
    (differ : ∀ p, A.out false p ≠ A.out true p) (hz : A.next false z = false)
    (h0 : ∃ v, w = z :: v)
    (h1 : ∀ p, ∃ u q v, w = u ++ z :: p :: q :: v ∧ run A false u = false)
    (h2 : ∀ p, ∃ u q v, w = u ++ p :: q :: v ∧ run A false u = true) :
    EnoughByAnswer A w := by
  intro M hM
  -- 記憶が違う2か所の同じ問題では、`M` の記憶も違う
  have key : ∀ p u v u' v', w = u ++ p :: v → w = u' ++ p :: v' → run A false u = false →
      run A false u' = true → run M false u ≠ run M false u' := by
    intro p u v u' v' hu hu' hc hc' he
    have e1 := out_at hM hu
    have e2 := out_at hM hu'
    rw [hc] at e1
    rw [hc', ← he, e1] at e2
    exact differ p e2
  have same : ∀ p u v u' v', w = u ++ p :: v → w = u' ++ p :: v' → run A false u = false →
      run A false u' = false → run M false u = run M false u' := by
    intro p u v u' v' hu hu' hc hc'
    obtain ⟨u2, q, v2, hw2, hc2⟩ := h2 p
    have k1 := key p u v u2 (q :: v2) hu hw2 hc hc2
    have k2 := key p u' v' u2 (q :: v2) hu' hw2 hc' hc2
    revert k1 k2
    cases run M false u <;> cases run M false u' <;> cases run M false u2 <;> simp
  obtain ⟨v0, hv0⟩ := h0
  have atz : ∀ u v, w = u ++ z :: v → run A false u = false → run M false u = false := by
    intro u v hu hc
    exact same z u v [] v0 hu (by simpa using hv0) hc rfl
  have next_run : ∀ (N : Machine P D) (u : List P) (p : P), run N false (u ++ [p]) = N.next (run N false u) p := by
    intro N u p
    rw [run_append]
    rfl
  have ats : ∀ p u v, w = u ++ p :: v → run A false u = false → run M false u = M.next false z := by
    intro p u v hu hc
    obtain ⟨u1, q, v1, hw1, hc1⟩ := h1 p
    have e1 : run M false u1 = false := atz u1 (p :: q :: v1) hw1 hc1
    have e2 : run M false (u1 ++ [z]) = M.next false z := by rw [next_run, e1]
    have e3 : run A false (u1 ++ [z]) = false := by rw [next_run, hc1, hz]
    rw [← e2]
    exact same p u v (u1 ++ [z]) (q :: v1) hu (by simp [hw1]) hc e3
  have hs : M.next false z = false := by
    have := ats z [] v0 (by simpa using hv0) rfl
    simpa [run] using this.symm
  have state : ∀ u p v, w = u ++ p :: v → run M false u = run A false u := by
    intro u p v hu
    cases hc : run A false u with
    | false => rw [ats p u v hu hc, hs]
    | true =>
      obtain ⟨u1, q, v1, hw1, hc1⟩ := h1 p
      have e3 : run A false (u1 ++ [z]) = false := by rw [next_run, hc1, hz]
      have hw1' : w = (u1 ++ [z]) ++ p :: q :: v1 := by simp [hw1]
      have k := key p (u1 ++ [z]) (q :: v1) u v hw1' hu e3 hc
      rw [ats p (u1 ++ [z]) (q :: v1) hw1' e3, hs] at k
      revert k
      cases run M false u <;> simp
  have occ : ∀ c p, ∃ u q v, w = u ++ p :: q :: v ∧ run A false u = c := by
    intro c p
    cases c with
    | false =>
      obtain ⟨u1, q, v1, hw1, hc1⟩ := h1 p
      exact ⟨u1 ++ [z], q, v1, by simp [hw1], by rw [next_run, hc1, hz]⟩
    | true => exact h2 p
  have ho : ∀ c p, M.out c p = A.out c p := by
    intro c p
    obtain ⟨u, q, v, hu, hc⟩ := occ c p
    have e := out_at hM hu
    rw [state u p (q :: v) hu, hc] at e
    exact e
  have hn : ∀ c p, M.next c p = A.next c p := by
    intro c p
    obtain ⟨u, q, v, hu, hc⟩ := occ c p
    have e1 := state u p (q :: v) hu
    have e2 := state (u ++ [p]) q v (by simp [hu])
    rw [next_run, next_run, e1, hc] at e2
    exact e2
  intro v
  exact answer_eq_of_same hn ho v false

/-- どの種類も1回は出てくるなら、途中式つきで足りる -/
theorem cover_enough {w : List P} (h1 : ∀ c p, ∃ u v, w = u ++ p :: v ∧ run A false u = c) :
    EnoughWithWorking A w := by
  intro M hM hW
  have key : ∀ (w : List P) (c : Bool), answer M c w = answer A c w → working M c w = working A c w →
      ∀ u p v, w = u ++ p :: v →
        M.out (run A c u) p = A.out (run A c u) p ∧ M.next (run A c u) p = A.next (run A c u) p := by
    intro w
    induction w with
    | nil => intro c _ _ u p v h; simp at h
    | cons p0 w ih =>
      intro c ha hk u p v h
      simp only [answer, working, List.cons.injEq] at ha hk
      cases u with
      | nil =>
        simp at h
        obtain ⟨h3, _⟩ := h
        subst h3
        exact ⟨ha.1, hk.1⟩
      | cons p1 u =>
        simp at h
        obtain ⟨h3, h4⟩ := h
        subst h3
        have ha2 := ha.2
        have hk2 := hk.2
        rw [hk.1] at ha2 hk2
        exact ih (A.next c p0) ha2 hk2 u p v h4
  have hall : ∀ c p, M.out c p = A.out c p ∧ M.next c p = A.next c p := by
    intro c p
    obtain ⟨u, v, hu, hc⟩ := h1 c p
    have := key w false hM hW u p v hu
    rw [hc] at this
    exact this
  intro v
  exact answer_eq_of_same (fun c p => (hall c p).2) (fun c p => (hall c p).1) v false

/-- 記憶が false から始まる部分。`p` の前に `zero` を置く。繰り上がる `p` のあとは、対の問題で戻る -/
def blocks (A : Machine P D) (zero : P) (compl : P → P) : List P → List P
  | [] => []
  | p :: m => (if A.next false p then [zero, p, compl p] else [zero, p]) ++ blocks A zero compl m

/-- 途中式つきのときは、`zero` を前に置かなくてよい -/
def blocksW (A : Machine P D) (compl : P → P) : List P → List P
  | [] => []
  | p :: m => (if A.next false p then [p, compl p] else [p]) ++ blocksW A compl m

/-- 記憶が true のままになる部分 -/
def stays (A : Machine P D) (compl : P → P) : List P → List P
  | [] => []
  | p :: m => (if A.next false p then [] else [compl p]) ++ stays A compl m

/-- `zero` とその対を除いた残り -/
def rest [DecidableEq P] (L : List P) (zero : P) (compl : P → P) : List P := (L.erase zero).erase (compl zero)

/-- 答えだけで足りる例題 -/
def byAnswer [DecidableEq P] (A : Machine P D) (L : List P) (zero : P) (compl : P → P) : List P :=
  zero :: (blocks A zero compl (rest L zero compl) ++ ([zero, compl zero, compl zero] ++
    (stays A compl (rest L zero compl) ++ [zero, zero])))

/-- 途中式つきで足りる例題 -/
def byWorking [DecidableEq P] (A : Machine P D) (L : List P) (zero : P) (compl : P → P) : List P :=
  zero :: (blocksW A compl (rest L zero compl) ++ ([compl zero, compl zero] ++
    (stays A compl (rest L zero compl) ++ [zero])))

theorem rest_length [DecidableEq P] (h : CarryLike A L zero compl) :
    (rest L zero compl).length + 2 = L.length := by
  have h1 := List.length_erase_of_mem (h.all zero)
  have h2 : compl zero ∈ L.erase zero := (List.mem_erase_of_ne h.top_ne_zero).mpr (h.all _)
  have h3 := List.length_erase_of_mem h2
  have h4 : 0 < L.length := List.length_pos_of_mem (h.all zero)
  have h5 : 0 < (L.erase zero).length := List.length_pos_of_mem h2
  unfold rest
  omega

theorem mem_rest [DecidableEq P] (h : CarryLike A L zero compl) (p : P) :
    p = zero ∨ p = compl zero ∨ p ∈ rest L zero compl := by
  by_cases h1 : p = zero
  · exact Or.inl h1
  · by_cases h2 : p = compl zero
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h1).mpr (h.all p))))

theorem blocks_length (A : Machine P D) (zero : P) (compl : P → P) (m : List P) :
    (blocks A zero compl m).length + (stays A compl m).length = 3 * m.length := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [blocks, stays, List.length_append, List.length_cons]
    split <;> simp <;> omega

theorem blocksW_length (A : Machine P D) (compl : P → P) (m : List P) :
    (blocksW A compl m).length + (stays A compl m).length = 2 * m.length := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [blocksW, stays, List.length_append, List.length_cons]
    split <;> simp <;> omega

theorem byAnswer_length [DecidableEq P] (h : CarryLike A L zero compl) :
    (byAnswer A L zero compl).length = 3 * L.length := by
  have h1 := rest_length h
  have h2 := blocks_length A zero compl (rest L zero compl)
  simp only [byAnswer, List.length_cons, List.length_append, List.length_nil]
  omega

theorem byWorking_length [DecidableEq P] (h : CarryLike A L zero compl) :
    (byWorking A L zero compl).length = 2 * L.length := by
  have h1 := rest_length h
  have h2 := blocksW_length A compl (rest L zero compl)
  simp only [byWorking, List.length_cons, List.length_append, List.length_nil]
  omega

theorem blocks_append (A : Machine P D) (zero : P) (compl : P → P) (m1 m2 : List P) :
    blocks A zero compl (m1 ++ m2) = blocks A zero compl m1 ++ blocks A zero compl m2 := by
  induction m1 with
  | nil => rfl
  | cons p m ih => simp [blocks, ih]

theorem blocksW_append (A : Machine P D) (compl : P → P) (m1 m2 : List P) :
    blocksW A compl (m1 ++ m2) = blocksW A compl m1 ++ blocksW A compl m2 := by
  induction m1 with
  | nil => rfl
  | cons p m ih => simp [blocksW, ih]

theorem stays_append (A : Machine P D) (compl : P → P) (m1 m2 : List P) :
    stays A compl (m1 ++ m2) = stays A compl m1 ++ stays A compl m2 := by
  induction m1 with
  | nil => rfl
  | cons p m ih => simp [stays, ih]

theorem run_blocks (h : CarryLike A L zero compl) (m : List P) : run A false (blocks A zero compl m) = false := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [blocks]
    rw [run_append]
    have h1 := h.compl_next p
    cases hp : A.next false p with
    | true => rw [hp] at h1; simp at h1; simp [run, h.zero_stay, hp, h1, ih]
    | false => simp [run, h.zero_stay, hp, ih]

theorem run_blocksW (h : CarryLike A L zero compl) (m : List P) : run A false (blocksW A compl m) = false := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [blocksW]
    rw [run_append]
    have h1 := h.compl_next p
    cases hp : A.next false p with
    | true => rw [hp] at h1; simp at h1; simp [run, hp, h1, ih]
    | false => simp [run, hp, ih]

theorem run_stays (h : CarryLike A L zero compl) (m : List P) : run A true (stays A compl m) = true := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    simp only [stays]
    rw [run_append]
    have h1 := h.compl_next p
    cases hp : A.next false p with
    | true => simp [run, ih]
    | false => rw [hp] at h1; simp at h1; simp [run, h1, ih]

theorem exists_cons {α : Type} (X : List α) (y : α) (Y : List α) : ∃ q v, X ++ y :: Y = q :: v := by
  cases X with
  | nil => exact ⟨y, Y, rfl⟩
  | cons x X => exact ⟨x, X ++ y :: Y, rfl⟩

theorem byAnswer_after [DecidableEq P] (h : CarryLike A L zero compl) (p : P) :
    ∃ u q v, byAnswer A L zero compl = u ++ zero :: p :: q :: v ∧ run A false u = false := by
  rcases mem_rest h p with hp | hp | hp
  · subst hp
    unfold byAnswer
    cases rest L p compl with
    | nil => exact ⟨[], compl p, _, rfl, rfl⟩
    | cons p' m =>
      cases hg : A.next false p' with
      | true => exact ⟨[], p', _, by simp only [blocks, hg]; rfl, rfl⟩
      | false => exact ⟨[], p', _, by simp only [blocks, hg]; rfl, rfl⟩
  · subst hp
    refine ⟨zero :: blocks A zero compl (rest L zero compl), compl zero,
      stays A compl (rest L zero compl) ++ [zero, zero], ?_, ?_⟩
    · simp [byAnswer]
    · simp only [run, h.zero_stay]; exact run_blocks h _
  · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hp
    unfold byAnswer
    rw [hm, blocks_append]
    have hu : run A false (zero :: blocks A zero compl m1) = false := by
      simp only [run, h.zero_stay]; exact run_blocks h _
    cases hg : A.next false p with
    | true =>
      refine ⟨zero :: blocks A zero compl m1, compl p, blocks A zero compl m2 ++ ([zero, compl zero, compl zero] ++
        (stays A compl (m1 ++ p :: m2) ++ [zero, zero])), ?_, hu⟩
      simp [blocks, hg]
    | false =>
      obtain ⟨q, v, hqv⟩ := exists_cons (blocks A zero compl m2) zero
        ([compl zero, compl zero] ++ (stays A compl (m1 ++ p :: m2) ++ [zero, zero]))
      refine ⟨zero :: blocks A zero compl m1, q, v, ?_, hu⟩
      rw [← hqv]
      simp [blocks, hg]

theorem byAnswer_true [DecidableEq P] (h : CarryLike A L zero compl) (p : P) :
    ∃ u q v, byAnswer A L zero compl = u ++ p :: q :: v ∧ run A false u = true := by
  have hpp : p = compl (compl p) := (h.compl_compl p).symm
  generalize hp' : compl p = p' at hpp
  subst hpp
  have hb : run A false (zero :: blocks A zero compl (rest L zero compl)) = false := by
    simp only [run, h.zero_stay]; exact run_blocks h _
  have ht : ∀ m, run A false ((zero :: blocks A zero compl (rest L zero compl)) ++
      ([zero, compl zero, compl zero] ++ stays A compl m)) = true := by
    intro m
    rw [run_append, hb, run_append]
    simp only [run, h.zero_stay, h.top_go, h.top_stay]
    exact run_stays h m
  rcases mem_rest h p' with hq | hq | hq
  · subst hq
    obtain ⟨q, v, hqv⟩ := exists_cons (stays A compl (rest L p' compl)) p' [p']
    refine ⟨(p' :: blocks A p' compl (rest L p' compl)) ++ [p', compl p'], q, v, ?_, ?_⟩
    · rw [← hqv]; simp [byAnswer]
    · rw [run_append, hb]; simp [run, h.zero_stay, h.top_go]
  · subst hq
    rw [h.compl_compl]
    refine ⟨(zero :: blocks A zero compl (rest L zero compl)) ++
      ([zero, compl zero, compl zero] ++ stays A compl (rest L zero compl)), zero, [], ?_, ht _⟩
    simp [byAnswer]
  · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hq
    cases hg : A.next false p' with
    | true =>
      obtain ⟨q, v, hqv⟩ := exists_cons (blocks A zero compl m2) zero
        ([compl zero, compl zero] ++ (stays A compl (m1 ++ p' :: m2) ++ [zero, zero]))
      refine ⟨(zero :: blocks A zero compl m1) ++ [zero, p'], q, v, ?_, ?_⟩
      · rw [← hqv]; unfold byAnswer; rw [hm, blocks_append]; simp [blocks, hg]
      · have hu : run A false (zero :: blocks A zero compl m1) = false := by
          simp only [run, h.zero_stay]; exact run_blocks h _
        rw [run_append, hu]; simp [run, h.zero_stay, hg]
    | false =>
      obtain ⟨q, v, hqv⟩ := exists_cons (stays A compl m2) zero [zero]
      refine ⟨(zero :: blocks A zero compl (rest L zero compl)) ++
        ([zero, compl zero, compl zero] ++ stays A compl m1), q, v, ?_, ht m1⟩
      rw [← hqv]; unfold byAnswer
      rw [show stays A compl (rest L zero compl) = stays A compl m1 ++ (compl p' :: stays A compl m2) by
        rw [hm, stays_append]; simp [stays, hg]]
      simp

theorem byAnswer_enough [DecidableEq P] (h : CarryLike A L zero compl) :
    EnoughByAnswer A (byAnswer A L zero compl) :=
  star_enough h.differ h.zero_stay ⟨_, rfl⟩ (byAnswer_after h) (byAnswer_true h)

theorem byWorking_cover [DecidableEq P] (h : CarryLike A L zero compl) (c : Bool) (p : P) :
    ∃ u v, byWorking A L zero compl = u ++ p :: v ∧ run A false u = c := by
  have hb : ∀ m, run A false (zero :: blocksW A compl m) = false := by
    intro m
    simp only [run, h.zero_stay]; exact run_blocksW h _
  cases c with
  | false =>
    rcases mem_rest h p with hp | hp | hp
    · subst hp
      exact ⟨[], _, rfl, rfl⟩
    · subst hp
      exact ⟨zero :: blocksW A compl (rest L zero compl), compl zero :: (stays A compl (rest L zero compl) ++ [zero]),
        by simp [byWorking], hb _⟩
    · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hp
      unfold byWorking
      rw [hm, blocksW_append]
      cases hg : A.next false p with
      | true =>
        exact ⟨zero :: blocksW A compl m1, compl p :: (blocksW A compl m2 ++ ([compl zero, compl zero] ++
          (stays A compl (m1 ++ p :: m2) ++ [zero]))), by simp [blocksW, hg], hb _⟩
      | false =>
        exact ⟨zero :: blocksW A compl m1, blocksW A compl m2 ++ ([compl zero, compl zero] ++
          (stays A compl (m1 ++ p :: m2) ++ [zero])), by simp [blocksW, hg], hb _⟩
  | true =>
    have hpp : p = compl (compl p) := (h.compl_compl p).symm
    generalize hp' : compl p = p' at hpp
    subst hpp
    have ht : ∀ m, run A false ((zero :: blocksW A compl (rest L zero compl)) ++
        ([compl zero, compl zero] ++ stays A compl m)) = true := by
      intro m
      rw [run_append, hb, run_append]
      simp only [run, h.top_go, h.top_stay]
      exact run_stays h m
    rcases mem_rest h p' with hq | hq | hq
    · subst hq
      refine ⟨(p' :: blocksW A compl (rest L p' compl)) ++ [compl p'],
        stays A compl (rest L p' compl) ++ [p'], by simp [byWorking], ?_⟩
      rw [run_append, hb]; simp [run, h.top_go]
    · subst hq
      rw [h.compl_compl]
      exact ⟨(zero :: blocksW A compl (rest L zero compl)) ++
        ([compl zero, compl zero] ++ stays A compl (rest L zero compl)), [], by simp [byWorking], ht _⟩
    · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hq
      cases hg : A.next false p' with
      | true =>
        refine ⟨(zero :: blocksW A compl m1) ++ [p'], blocksW A compl m2 ++ ([compl zero, compl zero] ++
          (stays A compl (m1 ++ p' :: m2) ++ [zero])), ?_, ?_⟩
        · unfold byWorking; rw [hm, blocksW_append]; simp [blocksW, hg]
        · rw [run_append, hb]; simp [run, hg]
      | false =>
        refine ⟨(zero :: blocksW A compl (rest L zero compl)) ++
          ([compl zero, compl zero] ++ stays A compl m1), stays A compl m2 ++ [zero], ?_, ht m1⟩
        unfold byWorking
        rw [show stays A compl (rest L zero compl) = stays A compl m1 ++ (compl p' :: stays A compl m2) by
          rw [hm, stays_append]; simp [stays, hg]]
        simp

theorem byWorking_enough [DecidableEq P] (h : CarryLike A L zero compl) :
    EnoughWithWorking A (byWorking A L zero compl) :=
  cover_enough (byWorking_cover h)

/-- 始めが `z z`、終わりが(記憶 true のときの)`z` と `z` なら、左から読む筆算では答えが合わない -/
theorem no_left_to_right {z : P} (differ : ∀ p, A.out false p ≠ A.out true p) (hz : A.next false z = false)
    (hz' : A.next true z = false) (R : List P) (hR : run A false (z :: z :: R) = true) (M : Machine P D) :
    (answer M false ((z :: z :: R) ++ [z, z]).reverse).reverse ≠ answer A false ((z :: z :: R) ++ [z, z]) := by
  intro h
  have h1 := congrArg List.reverse h
  rw [List.reverse_reverse] at h1
  have e1 : ((z :: z :: R) ++ [z, z]).reverse = [z, z] ++ (R.reverse ++ [z, z]) := by simp
  have e2 : (answer A false ((z :: z :: R) ++ [z, z])).reverse =
      [A.out false z, A.out true z] ++ ((answer A false R).reverse ++ [A.out false z, A.out false z]) := by
    rw [answer_append, hR]
    simp [answer, hz, hz']
  rw [e1, e2, answer_append] at h1
  have h2 := List.append_inj h1 (by simp [answer])
  rw [answer_append] at h2
  have h3 := List.append_inj h2.2 (by simp [answer_length])
  generalize run M (run M false [z, z]) R.reverse = q at h3
  have a := h2.1
  have b := h3.2
  simp [answer] at a b
  have hd := differ z
  -- 1桁目と2桁目から
  have hs : M.next false z = true := by
    cases hs : M.next false z with
    | true => rfl
    | false =>
      rw [hs] at a
      exact absurd (a.1.symm.trans a.2) hd
  rw [hs] at a
  -- 最後の2桁から
  have hq : q = false := by
    cases q with
    | false => rfl
    | true => exact absurd (b.1.symm.trans a.2) hd
  rw [hq, hs] at b
  exact absurd (b.2.symm.trans a.2) hd

theorem byAnswer_any [DecidableEq P] (h : CarryLike A L zero compl) :
    EnoughByAnswerAnyDirection A (byAnswer A L zero compl) := by
  refine ⟨byAnswer_enough h, ?_⟩
  intro M hM
  exfalso
  have hform : ∃ R, byAnswer A L zero compl = (zero :: zero :: R) ++ [zero, zero] ∧
      run A false (zero :: zero :: R) = true := by
    have ht : run A false (zero :: (blocks A zero compl (rest L zero compl) ++
        ([zero, compl zero, compl zero] ++ stays A compl (rest L zero compl)))) = true := by
      show run A (A.next false zero) _ = true
      rw [h.zero_stay, run_append, run_blocks h, run_append]
      simp only [run, h.zero_stay, h.top_go, h.top_stay]
      exact run_stays h _
    have hw : byAnswer A L zero compl = (zero :: (blocks A zero compl (rest L zero compl) ++
        ([zero, compl zero, compl zero] ++ stays A compl (rest L zero compl)))) ++ [zero, zero] := by
      simp [byAnswer]
    have hhead : ∃ R, blocks A zero compl (rest L zero compl) ++
        ([zero, compl zero, compl zero] ++ stays A compl (rest L zero compl)) = zero :: R := by
      cases rest L zero compl with
      | nil => exact ⟨_, rfl⟩
      | cons p m =>
        cases hg : A.next false p with
        | true => exact ⟨_, by simp only [blocks, hg]; rfl⟩
        | false => exact ⟨_, by simp only [blocks, hg]; rfl⟩
    obtain ⟨R, hR⟩ := hhead
    rw [hR] at ht hw
    exact ⟨R, hw, ht⟩
  obtain ⟨R, hw, hr⟩ := hform
  rw [hw] at hM
  exact no_left_to_right h.differ h.zero_stay h.zero_back R hr M hM

/-! ### まとめ -/

/-- 途中式つきなら、ちょうど 2 × (1桁の問題の種類) 桁 -/
theorem with_working [DecidableEq P] (h : CarryLike A L zero compl) :
    (∀ w, EnoughWithWorking A w → 2 * L.length ≤ w.length) ∧
    ∃ w, w.length = 2 * L.length ∧ EnoughWithWorking A w :=
  ⟨fun _ hw => working_lower h hw, _, byWorking_length h, byWorking_enough h⟩

/-- 答えだけなら、ちょうど 3 × (1桁の問題の種類) 桁 -/
theorem answer_only [DecidableEq P] (h : CarryLike A L zero compl) :
    (∀ w, EnoughByAnswer A w → 3 * L.length ≤ w.length) ∧
    ∃ w, w.length = 3 * L.length ∧ EnoughByAnswer A w :=
  ⟨fun _ hw => answer_lower h hw, _, byAnswer_length h, byAnswer_enough h⟩

/-- 読む向きを知らなくても、ちょうど 3 × (1桁の問題の種類) 桁 -/
theorem answer_only_any [DecidableEq P] (h : CarryLike A L zero compl) :
    (∀ w, EnoughByAnswerAnyDirection A w → 3 * L.length ≤ w.length) ∧
    ∃ w, w.length = 3 * L.length ∧ EnoughByAnswerAnyDirection A w :=
  ⟨fun _ hw => answer_lower h hw.1, _, byAnswer_length h, byAnswer_any h⟩

end

/-! ## 6 足し算、引き算、2倍 -/

/-- b進の数字をもれなく並べたもの -/
def digits : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (digits n).map Fin.succ

/-- 2つの並びの組をもれなく並べたもの -/
def product {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: l, m => m.map (fun x => (a, x)) ++ product l m

theorem digits_length : ∀ n, (digits n).length = n
  | 0 => rfl
  | n + 1 => by simp [digits, digits_length n]

theorem mem_digits : ∀ (n : Nat) (a : Fin n), a ∈ digits n
  | 0, a => a.elim0
  | n + 1, a => by
    cases a using Fin.cases with
    | zero => simp [digits]
    | succ i => simp only [digits, List.mem_cons, List.mem_map]; exact Or.inr ⟨i, mem_digits n i, rfl⟩

theorem digits_nodup : ∀ n, (digits n).Nodup
  | 0 => by simp [digits]
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro h
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i hi
    · exact List.Pairwise.map _ (fun a b hab h1 => hab (Fin.succ_inj.mp h1)) (digits_nodup n)

theorem product_length {α β : Type} (l : List α) (m : List β) : (product l m).length = l.length * m.length := by
  induction l with
  | nil => simp [product]
  | cons a l ih => simp [product, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_product {α β : Type} {l : List α} {m : List β} {a : α} {x : β} (ha : a ∈ l) (hx : x ∈ m) :
    (a, x) ∈ product l m := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [product, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with h | h
    · subst h; exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (ih h)

theorem fst_mem_of_mem_product {α β : Type} {l : List α} {m : List β} {p : α × β} (h : p ∈ product l m) : p.1 ∈ l := by
  induction l with
  | nil => simp [product] at h
  | cons c l ih =>
    simp only [product, List.mem_append, List.mem_map] at h
    rcases h with ⟨x, _, rfl⟩ | h
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (ih h)

theorem product_nodup {α β : Type} {l : List α} {m : List β} (hl : l.Nodup) (hm : m.Nodup) : (product l m).Nodup := by
  induction l with
  | nil => simp [product]
  | cons c l ih =>
    have hl' := List.nodup_cons.mp hl
    unfold product List.Nodup
    rw [List.pairwise_append]
    refine ⟨?_, ih hl'.2, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab h1 => hab (by simpa using h1)) hm
    · intro p hp q hq hpq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      subst hpq
      exact hl'.1 (fst_mem_of_mem_product hq)

/-- 並べた数字が表す数。右端の桁から並べる -/
def value {b : Nat} : List (Fin b) → Nat
  | [] => 0
  | d :: w => d.val + b * value w

/-- 足し算の筆算。1桁ぶんの問題は(上の数字, 下の数字)、記憶は繰り上がり -/
def addition (b : Nat) (hb : 2 ≤ b) : Machine (Fin b × Fin b) (Fin b) where
  next c p := decide (b ≤ p.1.val + p.2.val + c.toNat)
  out c p := ⟨(p.1.val + p.2.val + c.toNat) % b, Nat.mod_lt _ (by omega)⟩

/-- 引き算の筆算。1桁ぶんの問題は(上の数字, 下の数字)、記憶は借り -/
def subtraction (b : Nat) (hb : 2 ≤ b) : Machine (Fin b × Fin b) (Fin b) where
  next c p := decide (p.1.val < p.2.val + c.toNat)
  out c p := ⟨(b + p.1.val - (p.2.val + c.toNat)) % b, Nat.mod_lt _ (by omega)⟩

/-- 2倍の筆算。1桁ぶんの問題は1つの数字、記憶は繰り上がり -/
def doubling (b : Nat) (hb : 2 ≤ b) : Machine (Fin b) (Fin b) where
  next c a := decide (b ≤ 2 * a.val + c.toNat)
  out c a := ⟨(2 * a.val + c.toNat) % b, Nat.mod_lt _ (by omega)⟩

/-- 上の足し算は、本当の足し算になっている -/
theorem addition_correct (b : Nat) (hb : 2 ≤ b) : ∀ (w : List (Fin b × Fin b)) (c : Bool),
    value (answer (addition b hb) c w) + b ^ w.length * (run (addition b hb) c w).toNat =
      value (w.map Prod.fst) + value (w.map Prod.snd) + c.toNat
  | [], c => by simp [answer, run, value]
  | p :: w, c => by
    have ih := addition_correct b hb w ((addition b hb).next c p)
    simp only [answer, run, value, List.map_cons, List.length_cons]
    have h1 : ((addition b hb).out c p).val + b * ((addition b hb).next c p).toNat = p.1.val + p.2.val + c.toNat := by
      have ha := p.1.isLt
      have hd := p.2.isLt
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [addition]
      by_cases h : b ≤ p.1.val + p.2.val + c.toNat
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
        simp [h]
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp [h]
    have h2 : b ^ (w.length + 1) * (run (addition b hb) ((addition b hb).next c p) w).toNat =
        b * (b ^ w.length * (run (addition b hb) ((addition b hb).next c p) w).toNat) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ w.length) b, Nat.mul_assoc]
    rw [h2]
    have h3 := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add] at h3
    omega

/-- 上の引き算は、本当の引き算になっている(上 + 借りた分 = 下 + 答え) -/
theorem subtraction_correct (b : Nat) (hb : 2 ≤ b) : ∀ (w : List (Fin b × Fin b)) (c : Bool),
    value (w.map Prod.fst) + b ^ w.length * (run (subtraction b hb) c w).toNat =
      value (w.map Prod.snd) + c.toNat + value (answer (subtraction b hb) c w)
  | [], c => by simp [answer, run, value]
  | p :: w, c => by
    have ih := subtraction_correct b hb w ((subtraction b hb).next c p)
    simp only [answer, run, value, List.map_cons, List.length_cons]
    have h1 : p.1.val + b * ((subtraction b hb).next c p).toNat = p.2.val + c.toNat + ((subtraction b hb).out c p).val := by
      have ha := p.1.isLt
      have hd := p.2.isLt
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [subtraction]
      by_cases h : p.1.val < p.2.val + c.toNat
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp [h]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [h]
        omega
    have h2 : b ^ (w.length + 1) * (run (subtraction b hb) ((subtraction b hb).next c p) w).toNat =
        b * (b ^ w.length * (run (subtraction b hb) ((subtraction b hb).next c p) w).toNat) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ w.length) b, Nat.mul_assoc]
    rw [h2]
    have h3 := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add] at h3
    omega

/-- 上の2倍は、本当の2倍になっている -/
theorem doubling_correct (b : Nat) (hb : 2 ≤ b) : ∀ (w : List (Fin b)) (c : Bool),
    value (answer (doubling b hb) c w) + b ^ w.length * (run (doubling b hb) c w).toNat = 2 * value w + c.toNat
  | [], c => by simp [answer, run, value]
  | a :: w, c => by
    have ih := doubling_correct b hb w ((doubling b hb).next c a)
    simp only [answer, run, value, List.length_cons]
    have h1 : ((doubling b hb).out c a).val + b * ((doubling b hb).next c a).toNat = 2 * a.val + c.toNat := by
      have ha := a.isLt
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [doubling]
      by_cases h : b ≤ 2 * a.val + c.toNat
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
        simp [h]
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp [h]
    have h2 : b ^ (w.length + 1) * (run (doubling b hb) ((doubling b hb).next c a) w).toNat =
        b * (b ^ w.length * (run (doubling b hb) ((doubling b hb).next c a) w).toNat) := by
      rw [Nat.pow_succ, Nat.mul_comm (b ^ w.length) b, Nat.mul_assoc]
    rw [h2]
    have h3 := congrArg (fun x => b * x) ih
    simp only [Nat.mul_add] at h3
    rw [Nat.mul_left_comm b 2 (value w)] at h3
    omega

/-- その数字を最大の数字から引いたもの(10進なら 9 − a) -/
def nine {b : Nat} (a : Fin b) : Fin b := ⟨b - 1 - a.val, by have := a.isLt; omega⟩

theorem nine_nine {b : Nat} (a : Fin b) : nine (nine a) = a := by
  apply Fin.ext
  have := a.isLt
  simp only [nine]
  omega

theorem mod_ne {b x : Nat} (hb : 2 ≤ b) : x % b ≠ (x + 1) % b := by
  intro h
  have h1 := Nat.mod_add_div x b
  have h2 := Nat.mod_add_div (x + 1) b
  rw [← h] at h2
  have h3 : b * ((x + 1) / b) = b * (x / b) + 1 := by omega
  have h4 := congrArg (fun y => y % b) h3
  simp only [Nat.mul_mod_right, Nat.mul_add_mod] at h4
  rw [Nat.mod_eq_of_lt (by omega)] at h4
  omega

/-- 足し算は 3節の仮定を満たす。zero は 0+0、対は「各桁を最大の数字から引いた組」 -/
theorem addition_carryLike (b : Nat) (hb : 2 ≤ b) :
    CarryLike (addition b hb) (product (digits b) (digits b))
      (⟨0, by omega⟩, ⟨0, by omega⟩) (fun p => (nine p.1, nine p.2)) where
  nodup := product_nodup (digits_nodup b) (digits_nodup b)
  all p := mem_product (mem_digits b p.1) (mem_digits b p.2)
  differ p := by
    intro h
    have h1 := congrArg Fin.val h
    simp only [addition, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h1
    exact mod_ne hb h1
  zero_stay := by simp [addition]; omega
  zero_back := by simp [addition]; omega
  compl_compl p := by simp [nine_nine]
  compl_next p := by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    simp only [addition, nine, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    by_cases h : b ≤ p.1.val + p.2.val
    · have h3 : ¬ b ≤ b - 1 - p.1.val + (b - 1 - p.2.val) + 1 := by omega
      simp [h, h3]
    · have h3 : b ≤ b - 1 - p.1.val + (b - 1 - p.2.val) + 1 := by omega
      simp [h, h3]

/-- 引き算は 3節の仮定を満たす。zero は 1−0、対は「上下を入れかえた組」 -/
theorem subtraction_carryLike (b : Nat) (hb : 2 ≤ b) :
    CarryLike (subtraction b hb) (product (digits b) (digits b))
      (⟨1, by omega⟩, ⟨0, by omega⟩) (fun p => (p.2, p.1)) where
  nodup := product_nodup (digits_nodup b) (digits_nodup b)
  all p := mem_product (mem_digits b p.1) (mem_digits b p.2)
  differ p := by
    intro h
    have h0 := p.2.isLt
    have h1 := congrArg Fin.val h
    simp only [subtraction, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h1
    have h2 : b + p.1.val - p.2.val = (b + p.1.val - (p.2.val + 1)) + 1 := by omega
    rw [h2] at h1
    exact mod_ne hb h1.symm
  zero_stay := by simp [subtraction]
  zero_back := by simp [subtraction]
  compl_compl p := rfl
  compl_next p := by
    simp only [subtraction, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    by_cases h : p.1.val < p.2.val
    · have h3 : ¬ p.2.val < p.1.val + 1 := by omega
      simp [h, h3]
    · have h3 : p.2.val < p.1.val + 1 := by omega
      simp [h, h3]

/-- 2倍は 3節の仮定を満たす。zero は 0、対は「最大の数字から引いたもの」 -/
theorem doubling_carryLike (b : Nat) (hb : 2 ≤ b) :
    CarryLike (doubling b hb) (digits b) ⟨0, by omega⟩ nine where
  nodup := digits_nodup b
  all := mem_digits b
  differ a := by
    intro h
    have h1 := congrArg Fin.val h
    simp only [doubling, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at h1
    exact mod_ne hb h1
  zero_stay := by simp [doubling]; omega
  zero_back := by simp [doubling]; omega
  compl_compl := nine_nine
  compl_next a := by
    have h1 := a.isLt
    simp only [doubling, nine, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
    by_cases h : b ≤ 2 * a.val
    · have h3 : ¬ b ≤ 2 * (b - 1 - a.val) + 1 := by omega
      simp [h, h3]
    · have h3 : b ≤ 2 * (b - 1 - a.val) + 1 := by omega
      simp [h, h3]

theorem pairs_length (b : Nat) : (product (digits b) (digits b)).length = b * b := by
  rw [product_length, digits_length]

/-! ## 7 結論 -/

/-- **b進の足し算は、途中式つきの例題1問なら、ちょうど 2b² 桁で全部決まる。** -/
theorem addition_with_working (b : Nat) (hb : 2 ≤ b) :
    (∀ w, EnoughWithWorking (addition b hb) w → 2 * (b * b) ≤ w.length) ∧
    ∃ w, w.length = 2 * (b * b) ∧ EnoughWithWorking (addition b hb) w := by
  have h := with_working (addition_carryLike b hb)
  rwa [pairs_length] at h

/-- **b進の足し算は、答えだけの例題1問なら、ちょうど 3b² 桁で全部決まる。** -/
theorem addition_answer_only (b : Nat) (hb : 2 ≤ b) :
    (∀ w, EnoughByAnswer (addition b hb) w → 3 * (b * b) ≤ w.length) ∧
    ∃ w, w.length = 3 * (b * b) ∧ EnoughByAnswer (addition b hb) w := by
  have h := answer_only (addition_carryLike b hb)
  rwa [pairs_length] at h

/-- **読む向きを知らない人でも、ちょうど 3b² 桁で変わらない。** -/
theorem addition_answer_only_any (b : Nat) (hb : 2 ≤ b) :
    (∀ w, EnoughByAnswerAnyDirection (addition b hb) w → 3 * (b * b) ≤ w.length) ∧
    ∃ w, w.length = 3 * (b * b) ∧ EnoughByAnswerAnyDirection (addition b hb) w := by
  have h := answer_only_any (addition_carryLike b hb)
  rwa [pairs_length] at h

/-- 引き算も同じ -/
theorem subtraction_both (b : Nat) (hb : 2 ≤ b) :
    ((∀ w, EnoughWithWorking (subtraction b hb) w → 2 * (b * b) ≤ w.length) ∧
      ∃ w, w.length = 2 * (b * b) ∧ EnoughWithWorking (subtraction b hb) w) ∧
    ((∀ w, EnoughByAnswer (subtraction b hb) w → 3 * (b * b) ≤ w.length) ∧
      ∃ w, w.length = 3 * (b * b) ∧ EnoughByAnswer (subtraction b hb) w) := by
  have h1 := with_working (subtraction_carryLike b hb)
  have h2 := answer_only (subtraction_carryLike b hb)
  rw [pairs_length] at h1 h2
  exact ⟨h1, h2⟩

/-- 引き算も、読む向きを知らない人でも、ちょうど 3b² 桁で変わらない -/
theorem subtraction_answer_only_any (b : Nat) (hb : 2 ≤ b) :
    (∀ w, EnoughByAnswerAnyDirection (subtraction b hb) w → 3 * (b * b) ≤ w.length) ∧
    ∃ w, w.length = 3 * (b * b) ∧ EnoughByAnswerAnyDirection (subtraction b hb) w := by
  have h := answer_only_any (subtraction_carryLike b hb)
  rwa [pairs_length] at h

/-- 2倍は、1桁の問題が b 種類しかないので、2b 桁と 3b 桁 -/
theorem doubling_both (b : Nat) (hb : 2 ≤ b) :
    ((∀ w, EnoughWithWorking (doubling b hb) w → 2 * b ≤ w.length) ∧
      ∃ w, w.length = 2 * b ∧ EnoughWithWorking (doubling b hb) w) ∧
    ((∀ w, EnoughByAnswer (doubling b hb) w → 3 * b ≤ w.length) ∧
      ∃ w, w.length = 3 * b ∧ EnoughByAnswer (doubling b hb) w) := by
  have h1 := with_working (doubling_carryLike b hb)
  have h2 := answer_only (doubling_carryLike b hb)
  rw [digits_length] at h1 h2
  exact ⟨h1, h2⟩

/-- README の2進12桁の例題。000111010000(464)+ 001011000100(708)= 010010010100(1172)。
    読む順(右端の桁から)に並べてある -/
def example12 : List (Fin 2 × Fin 2) :=
  [(0, 0), (0, 0), (0, 1), (0, 0), (1, 0), (0, 0), (1, 1), (1, 1), (1, 0), (0, 1), (0, 0), (0, 0)]

/-- この1問の答えだけで、2進の足し算が全部決まる。読む向きを知らなくてもよい -/
theorem binary_example :
    EnoughByAnswerAnyDirection (addition 2 (by decide)) example12 ∧
    value (example12.map Prod.fst) = 464 ∧ value (example12.map Prod.snd) = 708 ∧
    value (answer (addition 2 (by decide)) false example12) = 1172 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h := byAnswer_any (addition_carryLike 2 (by decide))
  have he : byAnswer (addition 2 (by decide)) (product (digits 2) (digits 2))
      (⟨0, by omega⟩, ⟨0, by omega⟩) (fun p => (nine p.1, nine p.2)) = example12 := by decide
  rwa [he] at h

/-- 10進の足し算: 途中式つき200桁、答えだけ300桁 -/
theorem decimal :
    ((∀ w, EnoughWithWorking (addition 10 (by decide)) w → 200 ≤ w.length) ∧
      ∃ w, w.length = 200 ∧ EnoughWithWorking (addition 10 (by decide)) w) ∧
    ((∀ w, EnoughByAnswer (addition 10 (by decide)) w → 300 ≤ w.length) ∧
      ∃ w, w.length = 300 ∧ EnoughByAnswer (addition 10 (by decide)) w) :=
  ⟨addition_with_working 10 (by decide), addition_answer_only 10 (by decide)⟩

#print axioms addition_with_working
#print axioms addition_answer_only
#print axioms addition_answer_only_any
#print axioms subtraction_both
#print axioms subtraction_answer_only_any
#print axioms doubling_both
#print axioms binary_example
#print axioms decimal
#print axioms addition_correct
#print axioms subtraction_correct
#print axioms doubling_correct

end OneExample
