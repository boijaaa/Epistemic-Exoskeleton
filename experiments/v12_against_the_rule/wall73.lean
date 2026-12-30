/-
  規則 73　逃げる壁

  ■ 証明していること(黒 1 マスから始めた模様について)
  1. wall          段 7m+3 では、マス 4m-4 が黒、その右の 5 マスが白。これが「壁」。m = 0 から先、ずっと(4 節)
  2. sealed        段 7m+3 で、壁より内側のマスを何に取りかえても、壁とその外側は、その先ずっと変わらない(5 節)
                   だから、真ん中から外へは何も伝わらない
  3. exact_edge    段 7m+3 のマス 4m は白で、3 段後は黒。だから 3 段ごとのくり返しは、ここでは成り立たない(6 節)
                   v0.11 の stationary73(4t/7 より外側は 3 段ごとのくり返し)と合わせると、境目はちょうど 4t/7
  4. center        真ん中の列は、偶数段で黒、奇数段で白(6 節)

  ■ 証明していないこと
     真ん中の列と壁のあいだの部屋が、いつまでも静まらないこと。

  ■ 確かめ方
       lean wall73.lean
     Lean 4.13.0。外部パッケージなし。エラーが出ず、末尾の公理の一覧に sorryAx がなければ成立。

  ■ 人が読む所
     1 節の定義、4 節の Moves と、上に挙げた定理の文。

  ■ v0.11 の「壁」との違い
     v0.11 の tetrahedron.lean で、いつまでもできないと証明したのは、動かない壁(白・黒・黒・白)。
     ここの壁は、7 段ごとに 4 マス外へ動く。別のもの。

  ■ 出典
     2 節は v0.11 の last_9.lean の 9 節(外側の模様)と同じ文。
     真ん中の部分が 7 段で 4 マスずつ広がることは、Wolfram の本の注に観察として書かれている。
-/

namespace Wall

/-! ## 1. 定義 -/

/-- Wolfram の番号付け。左・中・右の 3 マスを 2 進数と見て、規則番号のその桁を次の状態にする。 -/
def rule (R : Nat) (l c r : Bool) : Bool := R.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- 時刻 t のマス x。時刻 0 では x = 0 だけが ON。 -/
def cell (R : Nat) : Nat → Int → Bool
  | 0, x => decide (x = 0)
  | t + 1, x => rule R (cell R t (x - 1)) (cell R t x) (cell R t (x + 1))

/-- 光の届いていない外側のマスの状態。 -/
def bg (R : Nat) : Nat → Bool
  | 0 => false
  | t + 1 => rule R (bg R t) (bg R t) (bg R t)

theorem cell_far (R t : Nat) (x : Int) (h : t < x.natAbs) : cell R t x = bg R t := by
  induction t generalizing x with
  | zero => simp only [cell, bg, decide_eq_false_iff_not]; omega
  | succ t ih => simp only [cell, bg, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]

/-- 左右を入れ替えた規則は、左右を入れ替えた模様になる。 -/
theorem mirror {R R' : Nat} (h : ∀ l c r, rule R' l c r = rule R r c l) (t : Nat) (x : Int) :
    cell R' t x = cell R t (-x) := by
  induction t generalizing x with
  | zero => exact decide_eq_decide.mpr (by omega)
  | succ t ih =>
    simp only [cell, h, ih]
    rw [show -(x - 1) = -x + 1 by omega, show -(x + 1) = -x - 1 by omega]


/-- 右端のマスは、いつも背景と違う色。 -/
theorem right_edge (R : Nat) (h : ∀ b, rule R (!b) b b = !rule R b b b) : ∀ t : Nat, cell R t t = !bg R t
  | 0 => rfl
  | t + 1 => by
    show rule R (cell R t ((t + 1 : Nat) - 1)) (cell R t (t + 1 : Nat)) (cell R t ((t + 1 : Nat) + 1)) = _
    rw [show ((t + 1 : Nat) : Int) - 1 = t by omega, cell_far R t ((t + 1 : Nat) : Int) (by omega),
      cell_far R t (((t + 1 : Nat) : Int) + 1) (by omega), right_edge R h t, h]
    rfl


/-- 右端から z 列目の斜めの列。段 t では、マス t - z。z が負なら、光の届いていない外側。 -/
def diag (R : Nat) (z : Int) (t : Nat) : Bool := cell R t (t - z)

/-! ## 2. 外側の模様(v0.11 と同じ)　両端から 3/7 の所までは、決まった模様になる

右端から z 列目の斜めの列は、1 本前と 2 本前の列から決まる(diag_rec)。規則 73 では、
中のマスが白で右のマスが黒なら、左のマスの色によらず次は白になる。だから、外側の 2 本の列が決まった模様に
落ち着くと、その内側の列も、白にそろえられた所から同じ模様に落ち着く。これを外側から順にたどる。 -/

theorem diag_rec (R : Nat) (z : Int) (t : Nat) :
    diag R z (t + 1) = rule R (diag R z t) (diag R (z - 1) t) (diag R (z - 2) t) := by
  show rule R (cell R t (((t + 1 : Nat) : Int) - z - 1)) (cell R t (((t + 1 : Nat) : Int) - z))
    (cell R t (((t + 1 : Nat) : Int) - z + 1)) = _
  simp only [diag]
  rw [show ((t + 1 : Nat) : Int) - z - 1 = (t : Int) - z by omega,
    show ((t + 1 : Nat) : Int) - z + 1 = (t : Int) - (z - 2) by omega,
    show ((t + 1 : Nat) : Int) - z = (t : Int) - (z - 1) by omega]

def tab73 : List Nat := [5, 3, 1, 10, 9, 8, 5, 12, 4, 10, 6, 2]

def tabBit (r s : Nat) : Bool := (tab73.getD r 0).testBit s

/-- 規則 73 の外側の模様。右端から z 列目(z ≥ 2)、段 t の色。z について 12 列ごと、t について 4 段ごとにくり返す。 -/
def w73 (z t : Nat) : Bool := tabBit ((z - 2) % 12) (t % 4)

theorem tab_rec : ∀ r, r < 12 → ∀ s, s < 4 →
    tabBit r ((s + 1) % 4) = rule 73 (tabBit r s) (tabBit ((r + 11) % 12) s) (tabBit ((r + 10) % 12) s) := by decide

theorem tab_shift : ∀ r, r < 12 → ∀ s, s < 4 → tabBit r s = tabBit ((r + 9) % 12) ((s + 1) % 4) := by decide

def ph (r : Nat) : Nat := (7 * (r / 3) + 3 * (r % 3) + 2) % 4

theorem tab_reset : ∀ r, r < 12 → tabBit ((r + 1) % 12) (ph r) = false ∧ tabBit r (ph r) = true := by decide

theorem tab_two : ∀ s, s < 4 → tabBit 0 ((s + 1) % 4) = rule 73 (tabBit 0 s) false (decide (s % 2 = 0)) := by decide

theorem tab_three : ∀ s, s < 4 → tabBit 1 ((s + 1) % 4) = rule 73 (tabBit 1 s) (tabBit 0 s) false := by decide

theorem w73_rec (z t : Nat) (hz : 4 ≤ z) : w73 z (t + 1) = rule 73 (w73 z t) (w73 (z - 1) t) (w73 (z - 2) t) := by
  have := tab_rec ((z - 2) % 12) (Nat.mod_lt _ (by decide)) (t % 4) (Nat.mod_lt _ (by decide))
  simp only [w73]
  rw [show (t + 1) % 4 = (t % 4 + 1) % 4 by omega, show (z - 1 - 2) % 12 = ((z - 2) % 12 + 11) % 12 by omega,
    show (z - 2 - 2) % 12 = ((z - 2) % 12 + 10) % 12 by omega]
  exact this

theorem w73_shift (z t : Nat) (hz : 5 ≤ z) : w73 z t = w73 (z - 3) (t + 1) := by
  have := tab_shift ((z - 2) % 12) (Nat.mod_lt _ (by decide)) (t % 4) (Nat.mod_lt _ (by decide))
  simp only [w73]
  rw [show (z - 3 - 2) % 12 = ((z - 2) % 12 + 9) % 12 by omega, show (t + 1) % 4 = (t % 4 + 1) % 4 by omega]
  exact this

theorem w73_per (z t : Nat) : w73 z (t + 4) = w73 z t := by
  simp only [w73]; rw [Nat.add_mod_right]

/-- 右端から z 列目が、外側の模様に落ち着く段。 -/
def g73 (z : Nat) : Nat := if z < 4 then 1 else 7 * ((z - 4) / 3) + 3 * ((z - 4) % 3) + 3

theorem g73_ge4 (z : Nat) (h : 4 ≤ z) : g73 z = 7 * ((z - 4) / 3) + 3 * ((z - 4) % 3) + 3 := if_neg (by omega)

theorem g73_lt4 (z : Nat) (h : z < 4) : g73 z = 1 := if_pos h

theorem g73_le (z : Nat) (hz : 2 ≤ z) : 3 * g73 z + 11 ≤ 7 * z := by
  by_cases h : z < 4
  · rw [g73_lt4 z h]; omega
  · rw [g73_ge4 z (by omega)]; omega

theorem g73_mono (z : Nat) (hz : 4 ≤ z) : g73 (z - 1) + 1 ≤ g73 z ∧ g73 (z - 2) + 1 ≤ g73 z := by
  rcases (show z = 4 ∨ z = 5 ∨ 6 ≤ z by omega) with rfl | rfl | h
  · decide
  · decide
  · rw [g73_ge4 z (by omega), g73_ge4 (z - 1) (by omega), g73_ge4 (z - 2) (by omega)]; omega

theorem g73_add12 (z : Nat) (hz : 4 ≤ z) : g73 (z + 12) = g73 z + 28 := by
  rw [g73_ge4 _ (by omega), g73_ge4 _ hz]; omega

theorem g73_period (z : Nat) (hz : 4 ≤ z) : ∀ m : Nat, g73 (z + 12 * m) = g73 z + 28 * m
  | 0 => rfl
  | m + 1 => by rw [show z + 12 * (m + 1) = (z + 12 * m) + 12 by omega, g73_add12 _ (by omega), g73_period z hz m]; omega

theorem reset_small : ∀ z, z < 16 → 4 ≤ z → w73 (z - 1) (g73 z - 1) = false ∧ w73 (z - 2) (g73 z - 1) = true := by
  decide

theorem reset73 (z : Nat) (hz : 4 ≤ z) : w73 (z - 1) (g73 z - 1) = false ∧ w73 (z - 2) (g73 z - 1) = true := by
  obtain ⟨z0, m, rfl, h1, h2⟩ : ∃ z0 m, z = z0 + 12 * m ∧ 4 ≤ z0 ∧ z0 < 16 :=
    ⟨4 + (z - 4) % 12, (z - 4) / 12, by omega, by omega, by omega⟩
  have hs := reset_small z0 h2 h1
  have hg := g73_period z0 h1 m
  have hg1 : 1 ≤ g73 z0 := by rw [g73_ge4 _ h1]; omega
  simp only [w73] at hs ⊢
  rw [hg, show (z0 + 12 * m - 1 - 2) % 12 = (z0 - 1 - 2) % 12 by omega,
    show (z0 + 12 * m - 2 - 2) % 12 = (z0 - 2 - 2) % 12 by omega,
    show (g73 z0 + 28 * m - 1) % 4 = (g73 z0 - 1) % 4 by omega]
  exact hs

theorem bg73 : ∀ t : Nat, bg 73 t = decide (t % 2 = 1)
  | 0 => rfl
  | t + 1 => by
    show rule 73 (bg 73 t) (bg 73 t) (bg 73 t) = _
    rw [bg73 t]
    by_cases h : t % 2 = 1
    · rw [decide_eq_true h, decide_eq_false (show ¬ ((t + 1) % 2 = 1) by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (show (t + 1) % 2 = 1 by omega)]; rfl

theorem diag73_0 (t : Nat) : diag 73 0 t = decide (t % 2 = 0) := by
  simp only [diag, Int.sub_zero]
  rw [right_edge 73 (by decide), bg73]
  by_cases h : t % 2 = 0
  · rw [decide_eq_false (show ¬ (t % 2 = 1) by omega), decide_eq_true h]; rfl
  · rw [decide_eq_true (show t % 2 = 1 by omega), decide_eq_false h]; rfl

theorem diag73_neg (t : Nat) (z : Int) (hz : z < 0) : diag 73 z t = decide (t % 2 = 1) := by
  simp only [diag]; rw [cell_far 73 t _ (by omega), bg73]

theorem diag73_1 : ∀ t, diag 73 1 t = false
  | 0 => rfl
  | t + 1 => by
    rw [diag_rec, diag73_1 t, show ((1 : Int) - 1) = 0 by decide, diag73_0, diag73_neg t _ (by decide)]
    by_cases h : t % 2 = 0
    · rw [decide_eq_true h, decide_eq_false (show ¬ (t % 2 = 1) by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (show t % 2 = 1 by omega)]; rfl

theorem diag73_2 : ∀ t, 1 ≤ t → diag 73 2 t = w73 2 t
  | 0, h => absurd h (by decide)
  | 1, _ => rfl
  | t + 2, _ => by
    rw [diag_rec, diag73_2 (t + 1) (by omega), show ((2 : Int) - 1) = 1 by decide, diag73_1,
      show ((2 : Int) - 2) = 0 by decide, diag73_0]
    have k := tab_two ((t + 1) % 4) (Nat.mod_lt _ (by decide))
    have e1 : (t + 2) % 4 = ((t + 1) % 4 + 1) % 4 := by omega
    have e2 : (t + 1) % 2 = (t + 1) % 4 % 2 := by omega
    show rule 73 (tabBit ((2 - 2) % 12) ((t + 1) % 4)) false (decide ((t + 1) % 2 = 0)) = tabBit ((2 - 2) % 12) ((t + 2) % 4)
    rw [e1, e2]
    exact k.symm

theorem diag73_3 : ∀ t, 1 ≤ t → diag 73 3 t = w73 3 t
  | 0, h => absurd h (by decide)
  | 1, _ => rfl
  | t + 2, _ => by
    rw [diag_rec, diag73_3 (t + 1) (by omega), show ((3 : Int) - 1) = 2 by decide,
      diag73_2 (t + 1) (by omega), show ((3 : Int) - 2) = 1 by decide, diag73_1]
    have k := tab_three ((t + 1) % 4) (Nat.mod_lt _ (by decide))
    have e1 : (t + 2) % 4 = ((t + 1) % 4 + 1) % 4 := by omega
    show rule 73 (tabBit ((3 - 2) % 12) ((t + 1) % 4)) (tabBit ((2 - 2) % 12) ((t + 1) % 4)) false =
      tabBit ((3 - 2) % 12) ((t + 2) % 4)
    rw [e1]
    exact k.symm

theorem rule73_reset (b : Bool) : rule 73 b false true = false := by cases b <;> rfl

/-- 右端から z 列目は、段 g73 z から先、外側の模様 w73 と同じになる。 -/
theorem settle73 : ∀ n : Nat, (∀ t, g73 (n + 2) ≤ t → diag 73 ((n + 2 : Nat) : Int) t = w73 (n + 2) t) ∧
    (∀ t, g73 (n + 3) ≤ t → diag 73 ((n + 3 : Nat) : Int) t = w73 (n + 3) t)
  | 0 => ⟨fun t ht => diag73_2 t (by rw [g73_lt4 _ (by decide)] at ht; exact ht),
          fun t ht => diag73_3 t (by rw [g73_lt4 _ (by decide)] at ht; exact ht)⟩
  | n + 1 => by
    obtain ⟨h2, h3⟩ := settle73 n
    refine ⟨h3, ?_⟩
    have hz : 4 ≤ n + 4 := by omega
    obtain ⟨m1, m2⟩ := g73_mono (n + 4) hz
    obtain ⟨r1, r2⟩ := reset73 (n + 4) hz
    have e1 : ((n + 4 : Nat) : Int) - 1 = ((n + 3 : Nat) : Int) := by omega
    have e2 : ((n + 4 : Nat) : Int) - 2 = ((n + 2 : Nat) : Int) := by omega
    have d1 : n + 4 - 1 = n + 3 := by omega
    have d2 : n + 4 - 2 = n + 2 := by omega
    rw [d1] at m1 r1
    rw [d2] at m2 r2
    have start : diag 73 ((n + 4 : Nat) : Int) (g73 (n + 4)) = w73 (n + 4) (g73 (n + 4)) := by
      have hg : g73 (n + 4) = (g73 (n + 4) - 1) + 1 := by omega
      rw [hg, diag_rec, w73_rec _ _ hz, e1, e2, h3 _ (by omega), h2 _ (by omega), d1, d2, r1, r2,
        rule73_reset, rule73_reset]
    show ∀ t, g73 (n + 4) ≤ t → diag 73 ((n + 4 : Nat) : Int) t = w73 (n + 4) t
    intro t ht
    induction t with
    | zero => have : 1 ≤ g73 (n + 4) := by rw [g73_ge4 _ hz]; omega
              omega
    | succ t ih =>
      by_cases e : t + 1 = g73 (n + 4)
      · rw [e]; exact start
      · have ht' : g73 (n + 4) ≤ t := by omega
        rw [diag_rec, w73_rec _ _ hz, ih ht', e1, e2, h3 _ (by omega), h2 _ (by omega), d1, d2]

/-- 結果 5。規則 73 の右側。右端から z 列目は、7z ≤ 3t の段 t では、外側の模様 w73 と同じ色になる。 -/
theorem outer73 (z t : Nat) (hz : 2 ≤ z) (h : 7 * z ≤ 3 * t) : cell 73 t ((t : Int) - z) = w73 z t := by
  have hg := g73_le z hz
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 2 := ⟨z - 2, by omega⟩
  exact (settle73 n).1 t (by omega)

/-! ## 3. 外側の色を、端まで 1 つの式で書く -/

/-- 右端から z 列目(z < 0 は光の届いていない外側)の、段 t の色。 -/
def rgt (z : Int) (t : Nat) : Bool :=
  if z < 0 then decide (t % 2 = 1) else if z = 0 then decide (t % 2 = 0) else if z = 1 then false else w73 z.toNat t

theorem right73 (t : Nat) (x : Int) (h : 7 * ((t : Int) - x) ≤ 3 * t) : cell 73 t x = rgt ((t : Int) - x) t := by
  have e : cell 73 t x = diag 73 ((t : Int) - x) t := by simp only [diag]; congr 1; omega
  unfold rgt
  by_cases h0 : (t : Int) - x < 0
  · rw [if_pos h0, e]; exact diag73_neg t _ h0
  · rw [if_neg h0]
    by_cases h1 : (t : Int) - x = 0
    · rw [if_pos h1, e, h1]; exact diag73_0 t
    · rw [if_neg h1]
      by_cases h2 : (t : Int) - x = 1
      · rw [if_pos h2, e, h2]; exact diag73_1 t
      · rw [if_neg h2]
        have hz : (((t : Int) - x).toNat : Int) = (t : Int) - x := Int.toNat_of_nonneg (by omega)
        have e2 : cell 73 t x = cell 73 t ((t : Int) - (((t : Int) - x).toNat : Nat)) := by congr 1; omega
        rw [e2]
        exact outer73 _ t (by omega) (by omega)

/-! ## 4. 壁 -/

/-- 3 マスから次の段の 1 マスを作り、並びを 1 段進める。両端の 1 マスずつは決まらないので落ちる。 -/
def nxt : List Bool → List Bool
  | a :: b :: c :: l => rule 73 a b c :: nxt (b :: c :: l)
  | _ => []

/-- マス x から右へ n マスの色。 -/
def seg (F : Int → Bool) (x : Int) : Nat → List Bool
  | 0 => []
  | n + 1 => F x :: seg F (x + 1) n

/-- 規則 73 で進む模様。始めの段は何でもよい。 -/
def Moves (F : Nat → Int → Bool) : Prop := ∀ t x, F (t + 1) x = rule 73 (F t (x - 1)) (F t x) (F t (x + 1))

theorem moves73 : Moves (cell 73) := fun _ _ => rfl

theorem nxt_seg {F : Nat → Int → Bool} (hF : Moves F) (t : Nat) :
    ∀ n x, nxt (seg (F t) x (n + 2)) = seg (F (t + 1)) (x + 1) n
  | 0, x => rfl
  | n + 1, x => by
    show rule 73 (F t x) (F t (x + 1)) (F t (x + 1 + 1)) :: nxt (seg (F t) (x + 1) (n + 2)) =
      F (t + 1) (x + 1) :: seg (F (t + 1)) (x + 1 + 1) n
    rw [nxt_seg hF t n (x + 1), hF t (x + 1), show x + 1 - 1 = x by omega]

def times : Nat → List Bool → List Bool
  | 0, l => l
  | k + 1, l => times k (nxt l)

theorem times_seg {F : Nat → Int → Bool} (hF : Moves F) (n : Nat) :
    ∀ k t x, times k (seg (F t) x (n + 2 * k)) = seg (F (t + k)) (x + k) n
  | 0, t, x => by rw [show x + ((0 : Nat) : Int) = x by omega]; rfl
  | k + 1, t, x => by
    show times k (nxt (seg (F t) x (n + 2 * k + 2))) = _
    rw [nxt_seg hF, times_seg hF n k (t + 1) (x + 1), show t + 1 + k = t + (k + 1) by omega,
      show x + 1 + (k : Int) = x + ((k + 1 : Nat) : Int) by omega]

/-- 段 7m+3 の、マス 4m-4 から i マス右の色。始めの 6 マスが壁(黒 1 つと白 5 つ)、その先は外側の模様。 -/
def W (m : Nat) (i : Nat) : Bool := if i < 6 then decide (i = 0) else rgt (3 * (m : Int) + 7 - i) (7 * m + 3)

def wordFrom (m : Nat) (i : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => W m i :: wordFrom m (i + 1) n

/-- m が 4 以上なら、壁とその右の 11 マスの並びは、m によらない。 -/
def P17 : List Bool := [true, false, false, false, false, false, false, false, true, false, true, false, true, true, true, false, false]

theorem W_far : ∀ r, r < 4 → ∀ i, i < 17 → 6 ≤ i →
    tabBit ((3 * r + 17 - i) % 12) ((3 * r + 3) % 4) = P17.getD i false := by decide

theorem W_near : ∀ i, i < 6 → decide (i = 0) = P17.getD i false := by decide

theorem W_big (m i : Nat) (hm : 4 ≤ m) (hi : i < 17) : W m i = P17.getD i false := by
  unfold W
  by_cases h : i < 6
  · rw [if_pos h]; exact W_near i h
  · rw [if_neg h]
    unfold rgt
    rw [if_neg (show ¬ 3 * (m : Int) + 7 - i < 0 by omega), if_neg (show ¬ 3 * (m : Int) + 7 - i = 0 by omega),
      if_neg (show ¬ 3 * (m : Int) + 7 - i = 1 by omega), ← W_far (m % 4) (by omega) i hi (by omega)]
    unfold w73
    have e1 : ((3 * (m : Int) + 7 - i).toNat - 2) % 12 = (3 * (m % 4) + 17 - i) % 12 := by omega
    have e2 : (7 * m + 3) % 4 = (3 * (m % 4) + 3) % 4 := by omega
    rw [e1, e2]

theorem word_big (m : Nat) (hm : 4 ≤ m) : ∀ n i, i + n ≤ 17 → wordFrom m i n = wordFrom 4 i n
  | 0, _, _ => rfl
  | n + 1, i, h => by
    simp only [wordFrom]
    rw [W_big m i hm (by omega), W_big 4 i (by decide) (by omega), word_big m hm n (i + 1) (by omega)]

/-- 壁の左の 3 マスが何色でも、7 段後には、4 マス右に同じ壁ができる。 -/
theorem seven_small : ∀ m, m < 5 → ∀ a b c : Bool,
    times 7 (a :: b :: c :: wordFrom m 0 17) = [true, false, false, false, false, false] := by decide

theorem seven (m : Nat) (a b c : Bool) :
    times 7 (a :: b :: c :: wordFrom m 0 17) = [true, false, false, false, false, false] := by
  by_cases h : m < 5
  · exact seven_small m h a b c
  · rw [word_big m (by omega) 17 0 (by decide)]; exact seven_small 4 (by decide) a b c

/-- 行 F が、マス 4m-4 から右の 17 マスに、壁と外側の並びを持っている。 -/
def Has (F : Int → Bool) (m : Nat) : Prop := ∀ i : Nat, i < 17 → F (4 * (m : Int) - 4 + i) = W m i

theorem seg_word {F : Int → Bool} {m : Nat} (h : Has F m) :
    ∀ n i : Nat, i + n ≤ 17 → seg F (4 * (m : Int) - 4 + i) n = wordFrom m i n
  | 0, _, _ => rfl
  | n + 1, i, hi => by
    simp only [seg, wordFrom]
    rw [h i (by omega), show 4 * (m : Int) - 4 + (i : Int) + 1 = 4 * (m : Int) - 4 + ((i + 1 : Nat) : Int) by omega,
      seg_word h n (i + 1) (by omega)]

theorem seg_get (G : Int → Bool) : ∀ (n i : Nat) (x : Int), i < n → (seg G x n).getD i false = G (x + i)
  | 0, i, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, x, _ => by
    show G x = G (x + ((0 : Nat) : Int)); congr 1; omega
  | n + 1, i + 1, x, h => by
    show (seg G (x + 1) n).getD i false = _
    rw [seg_get G n i (x + 1) (by omega)]; congr 1; omega

/-- 壁を持つ模様は、内側が何であっても、7 段後に 4 マス右で壁を持つ。 -/
theorem wall_step {F : Nat → Int → Bool} (hF : Moves F) (t m : Nat) (h : Has (F t) m) :
    ∀ i : Nat, i < 6 → F (t + 7) (4 * (m : Int) + i) = decide (i = 0) := by
  have e : seg (F t) (4 * (m : Int) - 7) (6 + 2 * 7) =
      F t (4 * (m : Int) - 7) :: F t (4 * (m : Int) - 7 + 1) :: F t (4 * (m : Int) - 7 + 1 + 1) :: wordFrom m 0 17 := by
    rw [← seg_word h 17 0 (by decide)]
    show F t (4 * (m : Int) - 7) :: F t (4 * (m : Int) - 7 + 1) :: F t (4 * (m : Int) - 7 + 1 + 1) ::
      seg (F t) (4 * (m : Int) - 7 + 1 + 1 + 1) 17 = _
    rw [show 4 * (m : Int) - 7 + 1 + 1 + 1 = 4 * (m : Int) - 4 + ((0 : Nat) : Int) by omega]
  have k := times_seg hF 6 7 t (4 * (m : Int) - 7)
  rw [e, seven, show 4 * (m : Int) - 7 + ((7 : Nat) : Int) = 4 * (m : Int) by omega] at k
  intro i hi
  rw [← seg_get (F (t + 7)) 6 i (4 * (m : Int)) hi, ← k]
  exact (show ∀ i, i < 6 → [true, false, false, false, false, false].getD i false = decide (i = 0) by decide) i hi

theorem has_of_six (m : Nat) (h : ∀ i : Nat, i < 6 → cell 73 (7 * m + 3) (4 * (m : Int) - 4 + i) = decide (i = 0)) :
    Has (cell 73 (7 * m + 3)) m := by
  intro i _
  unfold W
  by_cases h6 : i < 6
  · rw [if_pos h6]; exact h i h6
  · rw [if_neg h6, right73 _ _ (by omega)]
    congr 1; omega

theorem wall0 : ∀ i : Nat, i < 6 → cell 73 (7 * 0 + 3) (4 * ((0 : Nat) : Int) - 4 + i) = decide (i = 0) := by decide

/-- 結果 1。段 7m+3 では、マス 4m-4 が黒で、その右の 5 マスが白。どの m でも成り立つ。 -/
theorem wall : ∀ m i : Nat, i < 6 → cell 73 (7 * m + 3) (4 * (m : Int) - 4 + i) = decide (i = 0)
  | 0 => wall0
  | m + 1 => fun i hi => by
    have k := wall_step moves73 (7 * m + 3) m (has_of_six m (wall m)) i hi
    rw [show 7 * (m + 1) + 3 = 7 * m + 3 + 7 by omega,
      show 4 * ((m + 1 : Nat) : Int) - 4 + (i : Int) = 4 * (m : Int) + i by omega]
    exact k

theorem wall_has (m : Nat) : Has (cell 73 (7 * m + 3)) m := has_of_six m (wall m)

/-! ## 5. 内側を何に取りかえても、壁とその外側は変わらない -/

/-- マス a から右が同じ 2 つの模様は、n 段後には、マス a+n から右が同じ。 -/
theorem cone {F G : Nat → Int → Bool} (hF : Moves F) (hG : Moves G) (t s : Nat) (a : Int)
    (h : ∀ x, a ≤ x → F t x = G s x) : ∀ n : Nat, ∀ x, a + n ≤ x → F (t + n) x = G (s + n) x
  | 0, x, hx => h x (by omega)
  | n + 1, x, hx => by
    show F (t + n + 1) x = G (s + n + 1) x
    rw [hF, hG, cone hF hG t s a h n (x - 1) (by omega), cone hF hG t s a h n x (by omega),
      cone hF hG t s a h n (x + 1) (by omega)]

/-- 結果 2。段 7m+3 の行の、マス 4m-4 より左を何に取りかえても(F の始めの行)、
    7n 段後の、マス 4(m+n)-4 とその右は、もとの模様と同じ。 -/
theorem sealed (F : Nat → Int → Bool) (hF : Moves F) (m : Nat)
    (h : ∀ x, 4 * (m : Int) - 4 ≤ x → F 0 x = cell 73 (7 * m + 3) x) :
    ∀ n : Nat, ∀ x, 4 * ((m + n : Nat) : Int) - 4 ≤ x → F (7 * n) x = cell 73 (7 * (m + n) + 3) x
  | 0, x, hx => h x hx
  | n + 1, x, hx => by
    have ih := sealed F hF m h n
    have hHas : Has (F (7 * n)) (m + n) := fun i hi => by rw [ih _ (by omega)]; exact wall_has (m + n) i hi
    rw [show 7 * (n + 1) = 7 * n + 7 by omega, show 7 * (m + (n + 1)) + 3 = 7 * (m + n) + 3 + 7 by omega]
    by_cases hfar : 4 * ((m + n : Nat) : Int) + 3 ≤ x
    · exact cone hF moves73 (7 * n) (7 * (m + n) + 3) _ ih 7 x (by omega)
    · obtain ⟨i, hi, rfl⟩ : ∃ i : Nat, i < 6 ∧ x = 4 * ((m + n : Nat) : Int) + i :=
        ⟨(x - 4 * ((m + n : Nat) : Int)).toNat, by omega, by omega⟩
      rw [wall_step hF (7 * n) (m + n) hHas i hi, wall_step moves73 (7 * (m + n) + 3) (m + n) (wall_has (m + n)) i hi]

/-! ## 6. 境目はちょうど 4t/7。真ん中の列は白黒交互 -/

theorem three_small : ∀ m, m < 5 → times 3 (wordFrom m 1 7) = [true] := by decide

/-- 結果 3。段 7m+3 のマス 4m は白、3 段後は黒。3 段ごとのくり返しは、ここより外側でしか成り立たない。 -/
theorem exact_edge (m : Nat) : cell 73 (7 * m + 3) (4 * (m : Int)) = false ∧ cell 73 (7 * m + 3 + 3) (4 * (m : Int)) = true := by
  refine ⟨?_, ?_⟩
  · have := wall m 4 (by decide)
    rw [show 4 * (m : Int) - 4 + ((4 : Nat) : Int) = 4 * (m : Int) by omega] at this
    exact this
  · have k := times_seg moves73 1 3 (7 * m + 3) (4 * (m : Int) - 4 + ((1 : Nat) : Int))
    rw [show 1 + 2 * 3 = 7 by decide, seg_word (wall_has m) 7 1 (by decide)] at k
    have e : times 3 (wordFrom m 1 7) = [true] := by
      by_cases h : m < 5
      · exact three_small m h
      · rw [word_big m (by omega) 7 1 (by decide)]; exact three_small 4 (by decide)
    rw [e, show 4 * (m : Int) - 4 + ((1 : Nat) : Int) + ((3 : Nat) : Int) = 4 * (m : Int) by omega] at k
    have := seg_get (cell 73 (7 * m + 3 + 3)) 1 0 (4 * (m : Int)) (by decide)
    rw [← k, show 4 * (m : Int) + ((0 : Nat) : Int) = 4 * (m : Int) by omega] at this
    exact this.symm

/-- 奇数番目のマスが黒なら、その両どなりも黒。 -/
theorem odd_cells : ∀ (t : Nat) (y : Int), cell 73 t (2 * y + 1) = true → cell 73 t (2 * y) = true ∧ cell 73 t (2 * y + 2) = true
  | 0, y, h => absurd (of_decide_eq_true h) (by omega)
  | t + 1, y, h => by
    have h' : rule 73 (cell 73 t (2 * y)) (cell 73 t (2 * y + 1)) (cell 73 t (2 * y + 2)) = true := by
      rw [← h]
      show _ = rule 73 (cell 73 t (2 * y + 1 - 1)) (cell 73 t (2 * y + 1)) (cell 73 t (2 * y + 1 + 1))
      rw [show 2 * y + 1 - 1 = 2 * y by omega, show 2 * y + 1 + 1 = 2 * y + 2 by omega]
    have i1 := odd_cells t y
    have i0 := odd_cells t (y - 1)
    have i2 := odd_cells t (y + 1)
    rw [show 2 * (y - 1) + 1 = 2 * y - 1 by omega, show 2 * (y - 1) + 2 = 2 * y by omega] at i0
    rw [show 2 * (y + 1) = 2 * y + 2 by omega] at i2
    have el : cell 73 (t + 1) (2 * y) = rule 73 (cell 73 t (2 * y - 1)) (cell 73 t (2 * y)) (cell 73 t (2 * y + 1)) := rfl
    have er : cell 73 (t + 1) (2 * y + 2) = rule 73 (cell 73 t (2 * y + 1)) (cell 73 t (2 * y + 2)) (cell 73 t (2 * y + 2 + 1)) := by
      show rule 73 (cell 73 t (2 * y + 2 - 1)) _ _ = _
      rw [show 2 * y + 2 - 1 = 2 * y + 1 by omega]
    rw [el, er]
    revert h' i0 i1 i2
    cases cell 73 t (2 * y - 1) <;> cases cell 73 t (2 * y) <;> cases cell 73 t (2 * y + 1) <;>
      cases cell 73 t (2 * y + 2) <;> cases cell 73 t (2 * y + 2 + 1) <;> simp (config := {decide := true})

/-- 結果 4。真ん中の列は、偶数段で黒、奇数段で白。 -/
theorem center : ∀ t : Nat, cell 73 t 0 = decide (t % 2 = 0)
  | 0 => rfl
  | t + 1 => by
    have sym : cell 73 t (0 - 1) = cell 73 t (0 + 1) := mirror (R := 73) (by decide) t (0 - 1)
    have o := odd_cells t 0
    rw [show 2 * (0 : Int) + 1 = 0 + 1 by decide, show 2 * (0 : Int) = 0 by decide] at o
    have ih := center t
    show rule 73 (cell 73 t (0 - 1)) (cell 73 t 0) (cell 73 t (0 + 1)) = _
    rw [sym]
    by_cases e : t % 2 = 0
    · rw [ih, decide_eq_true e, decide_eq_false (show ¬ (t + 1) % 2 = 0 by omega)]
      cases cell 73 t (0 + 1) <;> rfl
    · have h0 : cell 73 t 0 = false := by rw [ih]; exact decide_eq_false e
      rw [h0, decide_eq_true (show (t + 1) % 2 = 0 by omega)]
      cases h : cell 73 t (0 + 1)
      · rfl
      · have := (o h).1; rw [h0] at this; exact absurd this (by decide)

#print axioms wall
#print axioms sealed
#print axioms exact_edge
#print axioms center

end Wall
