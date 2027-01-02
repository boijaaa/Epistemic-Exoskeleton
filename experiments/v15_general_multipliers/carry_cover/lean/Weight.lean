import any_base

/-!
  グループ分けが一意であることの整数重み証明書。

  名前 v と数字 p に重み W(v,p) を付ける。どの自由組も本来の名前を
  付けるときだけ合計が最小なら、一意性が従う。各数字で全ての名前が
  ちょうど1回使われるので、総和が変わらないためである。
  重みの探し方は信頼しない。検査するのは厳密な整数不等式だけ。
-/
namespace Weight
open Multiplication
open Recipe (total total_map total_append total_perm total_congr perm_of_nodup)
abbrev Block := Nat × List Nat
abbrev Cell := Nat × Nat
abbrev Matrix := List (List Nat)

def wt (W : Matrix) (r p : Nat) := (W.getD r []).getD p 0

def cells : List Block → List Cell
  | [] => []
  | (r,ps)::gs => (ps.map (fun p => (r,p))) ++ cells gs

theorem mem_cells (x : Cell) (gs : List Block) :
    x ∈ cells gs ↔ ∃ g ∈ gs, g.1 = x.1 ∧ x.2 ∈ g.2 := by
  obtain ⟨r,p⟩ := x
  induction gs with
  | nil => simp [cells]
  | cons g gs ih =>
    obtain ⟨u,qs⟩ := g
    simp [cells, ih, List.mem_append, eq_comm]
    rw [and_comm]

def distinct : List Cell → Bool
  | [] => true
  | x::xs => !(xs.contains x) && distinct xs

theorem distinct_ok {l : List Cell} (h : distinct l = true) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [distinct, Bool.and_eq_true] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, ih h.2⟩

def sep (m s : Nat) (W : Matrix) (g : Block) : Bool :=
  g.2.contains s || allBelow m fun v =>
    v == g.1 || decide (total (wt W g.1) g.2 < total (wt W v) g.2)

/-- A one-to-one renaming of a finite list onto itself preserves every total. -/
theorem shuffle {xs : List Cell} (d : xs.Nodup) (f : Cell → Cell)
    (into : ∀ x ∈ xs, f x ∈ xs)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (w : Cell → Nat) :
    total (fun x => w (f x)) xs = total w xs := by
  have d' : (xs.map f).Nodup := by
    show List.Pairwise _ (List.map _ _)
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun ha hb hab he => hab (inj _ ha _ hb he)) d
  rw [← total_map]
  apply total_perm
  apply perm_of_nodup d' d
  intro a
  rw [List.mem_map]
  exact ⟨fun ⟨x,hx,he⟩ => he ▸ into x hx, surjective_of_injective xs d f into inj a⟩

theorem split_total (W : Matrix) (name : Nat → Nat → Nat) (gs : List Block) :
    total (fun x => wt W (name x.2 x.1) x.2) (cells gs) =
    total (fun g => total (fun p => wt W (name p g.1) p) g.2) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨r,ps⟩ := g
    rw [cells, total_append, total_map, ih]
    rfl

theorem exact_min {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) (he : total g l = total f l) :
    ∀ a ∈ l, f a = g a := by
  have monotone (L : List α) (hl : ∀ a ∈ L, f a ≤ g a) : total f L ≤ total g L := by
    induction L with
    | nil => exact Nat.le_refl _
    | cons a L ih =>
      exact Nat.add_le_add (hl _ (List.mem_cons_self _ _))
        (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (List.mem_cons_self _ _)
    have h₂ : ∀ x ∈ l, f x ≤ g x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h₃ := monotone _ h₂
    simp only [Recipe.total] at he
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · exact ih h₂ (by omega) x hx

theorem unique {m K s : Nat} {gs : List Block} {W : Matrix} (name : Nat → Nat → Nat)
    (anchor : ∀ r, r < m → name s r = r)
    (inj : ∀ p, p < K → ∀ r r', r < m → r' < m → name p r = name p r' → r = r')
    (valid : ∀ g ∈ gs, g.1 < m ∧ (∀ p ∈ g.2, p < K) ∧ ∃ v, v < m ∧ ∀ p ∈ g.2, name p g.1 = v)
    (hd : distinct (cells gs) = true)
    (cover : ∀ r, r < m → ∀ p, p < K → (r,p) ∈ cells gs)
    (cert : gs.all (sep m s W) = true) :
    ∀ g ∈ gs, ∀ p ∈ g.2, name p g.1 = g.1 := by
  let f : Cell → Cell := fun x => (name x.2 x.1,x.2)
  have bounds : ∀ x ∈ cells gs, x.1 < m ∧ x.2 < K ∧ name x.2 x.1 < m := by
    intro x hx
    obtain ⟨g,hg,e,hp⟩ := (mem_cells _ _).mp hx
    obtain ⟨hr,hdig,v,hv,hn⟩ := valid g hg
    rw [← e, hn _ hp]
    exact ⟨hr,hdig _ hp,hv⟩
  have into : ∀ x ∈ cells gs, f x ∈ cells gs :=
    fun x hx => cover _ (bounds x hx).2.2 _ (bounds x hx).2.1
  have one : ∀ x ∈ cells gs, ∀ y ∈ cells gs, f x = f y → x = y := by
    rintro ⟨r,p⟩ hx ⟨r',q⟩ hy h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (inj _ (bounds _ hx).2.1 _ _ (bounds _ hx).1 (bounds _ hy).1 e) rfl
  let low : Block → Nat := fun g => total (wt W g.1) g.2
  let actual : Block → Nat := fun g => total (fun p => wt W (name p g.1) p) g.2
  have eq : total actual gs = total low gs := by
    have h := shuffle (distinct_ok hd) f into one (fun x => wt W x.1 x.2)
    exact (split_total W name gs).symm.trans
      (h.trans (split_total W (fun _ r => r) gs))
  have step : ∀ g ∈ gs, low g = actual g ∧ (∀ p ∈ g.2, name p g.1 = g.1) ∨ low g < actual g := by
    intro g hg
    obtain ⟨hr,_,v,hv,hn⟩ := valid g hg
    have e : actual g = total (wt W v) g.2 := by
      apply total_congr
      intro p hp
      rw [hn _ hp]
    by_cases h : v = g.1
    · left
      rw [h] at e hn
      exact ⟨e.symm, hn⟩
    right
    have hc := List.all_eq_true.mp cert g hg
    unfold sep at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with hs|hw
    · have he := hn s (by simpa using hs)
      exact False.elim (h (he.symm.trans (anchor _ hr)))
    · have hh := allBelow_iff.mp hw v hv
      rw [e]
      rw [Bool.or_eq_true] at hh
      rcases hh with he|he
      · exact False.elim (h (beq_iff_eq.mp he))
      · exact of_decide_eq_true he
  have le : ∀ g ∈ gs, low g ≤ actual g := by
    intro g hg
    rcases step g hg with h|h
    · exact Nat.le_of_eq h.1
    · exact Nat.le_of_lt h
  intro g hg
  rcases step g hg with h|h
  · exact h.2
  · exact False.elim (Nat.ne_of_lt h (exact_min gs low actual le eq g hg))

def checkW (m K s : Nat) (T : List (Nat × Nat × Nat)) (gs : List Block) (W : Matrix) : Bool :=
  allBelow (m * K) (fun t => T.any fun e => e.1 == t) &&
  gs.all (fun g => decide (g.1 < m) && g.2.all (fun p => decide (p < K)) &&
    match g.2 with
    | [] => false
    | p :: ps => connected T g.1 [p] ps) &&
  distinct (cells gs) &&
  allBelow m (fun r => allBelow K fun p => gs.any fun g => g.1 == r && g.2.contains p) &&
  gs.all (sep m s W)

/-- v0.14 の enough_of_check の前半を再利用し、探索を整数重みで置換。 -/
theorem enough_of_weights {m K : Nat} {D : Type} (A : Machine (Fin m) (Fin K) D) (s0 : Fin m) (w : List (Fin K))
    (differ : ∀ p r r', A.out r p = A.out r' p → r = r') (Ss : List (Fin m)) (hSs : Ss.Nodup) (hS : ∀ r, r ∈ Ss)
    (s : Fin K) (gs : List (Nat × List Nat)) (W : Matrix) (h : checkW m K s.val (codes A s0 w) gs W = true) :
    EnoughByAnswer A s0 w := by
  simp only [checkW, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have mem_codes : ∀ e, e ∈ codes A s0 w → ∃ t q, (t, q) ∈ trans A s0 w ∧
      e = (t.1.val * K + t.2.val, (A.next t.1 t.2).val, q.val) := by
    intro e he
    obtain ⟨⟨t, q⟩, h6, h7⟩ := List.mem_map.mp he
    exact ⟨t, q, h6, h7.symm⟩
  refine enough_of_rigid (s := s) differ Ss hSs hS ?_ ?_
  · intro t
    have h6 := allBelow_iff.mp h1 (t.1.val * K + t.2.val) (by
      have h7 := Nat.mul_le_mul_right K (Nat.succ_le_of_lt t.1.isLt)
      have h8 := t.2.isLt
      rw [Nat.succ_mul] at h7
      omega)
    obtain ⟨e, he, h7⟩ := List.any_eq_true.mp h6
    obtain ⟨t', q, h8, h9⟩ := mem_codes e he
    have h10 : t'.1.val * K + t'.2.val = t.1.val * K + t.2.val := by
      have := beq_iff_eq.mp h7
      rw [h9] at this
      exact this
    obtain ⟨h11, h12⟩ := cell_eq t'.2.isLt t.2.isLt h10
    refine ⟨q, ?_⟩
    have h13 : t' = t := Prod.ext (Fin.ext h11) (Fin.ext h12)
    rw [← h13]; exact h8
  · intro σ hσs hσ hσT
    let name : Nat → Nat → Nat := fun p r => if h : p < K ∧ r < m then (σ ⟨p, h.1⟩ ⟨r, h.2⟩).val else 0
    have hname : ∀ (p : Fin K) (r : Fin m), name p.val r.val = (σ p r).val := by
      intro p r
      show (if h : p.val < K ∧ r.val < m then _ else _) = _
      rw [dif_pos ⟨p.isLt, r.isLt⟩]
    have hT : ∀ e ∈ codes A s0 w, ∀ e' ∈ codes A s0 w, e.1 = e'.1 → name e.2.2 e.2.1 = name e'.2.2 e'.2.1 := by
      intro e he e' he' heq
      obtain ⟨t, q, h6, rfl⟩ := mem_codes e he
      obtain ⟨t', q', h7, rfl⟩ := mem_codes e' he'
      obtain ⟨h8, h9⟩ := cell_eq t.2.isLt t'.2.isLt heq
      have h10 : t = t' := Prod.ext (Fin.ext h8) (Fin.ext h9)
      subst h10
      show name q.val (A.next t.1 t.2).val = name q'.val (A.next t.1 t.2).val
      rw [hname, hname, hσT t q q' h6 h7]
    have hgs : ∀ g ∈ gs, g.1 < m ∧ (∀ p ∈ g.2, p < K) ∧ ∃ v, v < m ∧ ∀ p ∈ g.2, name p g.1 = v := by
      intro g hg
      have h6 := List.all_eq_true.mp h2 g hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      obtain ⟨⟨h7, h8⟩, h9⟩ := h6
      have h10 : ∀ p ∈ g.2, p < K := fun p hp => of_decide_eq_true (List.all_eq_true.mp h8 p hp)
      refine ⟨h7, h10, ?_⟩
      match hg2 : g.2 with
      | [] => rw [hg2] at h9; simp at h9
      | p :: ps =>
        rw [hg2] at h9 h10
        have hp := h10 p (List.mem_cons_self _ _)
        refine ⟨name p g.1, ?_, ?_⟩
        · have := hname ⟨p, hp⟩ ⟨g.1, h7⟩
          simp only at this
          rw [this]; exact (σ _ _).isLt
        · intro q hq
          rcases List.mem_cons.mp hq with hq | hq
          · rw [hq]
          · exact connected_sound name hT _ ps [p] h9 (by simp) q hq

    have cover : ∀ r, r < m → ∀ p, p < K → (r,p) ∈ cells gs := by
      intro r hr p hp
      have hc := allBelow_iff.mp (allBelow_iff.mp h4 r hr) p hp
      obtain ⟨g,hg,he⟩ := List.any_eq_true.mp hc
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      exact (mem_cells _ _).mpr ⟨g,hg,he.1,by simpa using he.2⟩
    have h6 := unique name (fun r hr => by
        have := hname s ⟨r, hr⟩
        simp only at this
        rw [this, hσs])
      (fun p hp r r' hr hr' hrr => by
        have e1 := hname ⟨p, hp⟩ ⟨r, hr⟩
        have e2 := hname ⟨p, hp⟩ ⟨r', hr'⟩
        simp only at e1 e2
        rw [e1, e2] at hrr
        exact congrArg Fin.val (hσ _ _ _ (Fin.ext hrr))) hgs h3 cover h5
    intro p r
    obtain ⟨g,hg,he,hp⟩ := (mem_cells _ _).mp (cover r.val r.isLt p.val p.isLt)
    have hf := h6 g hg p.val hp
    change g.1 = r.val at he
    rw [he, hname] at hf
    exact Fin.ext hf

/-- 入力の値 N を b 進で n 桁取り出す。上位のゼロも含む。 -/
def unpackWord (b : Nat) (hb : 0 < b) : Nat → Nat → List (Fin b)
  | 0, _ => []
  | n+1, N => ⟨N % b, Nat.mod_lt _ hb⟩ :: unpackWord b hb n (N / b)

theorem unpackWord_length (b : Nat) (hb : 0 < b) : ∀ n N, (unpackWord b hb n N).length = n
  | 0, _ => rfl
  | n+1, N => by simp [unpackWord, unpackWord_length b hb n]

theorem produce {b j : Nat} {hj : 0 < j} {hjb : j ≤ b} {s n N : Nat} (hs : s < b)
    {gs : List Block} {W : Matrix}
    (h : checkW j b s (codes (times b j hj hjb) ⟨0,hj⟩ (unpackWord b (by omega) n N)) gs W = true) :
    ∃ w, w.length = n ∧ EnoughByAnswer (times b j hj hjb) ⟨0,hj⟩ w :=
  ⟨unpackWord b (by omega) n N, unpackWord_length _ _ _ _,
    enough_of_weights (times b j hj hjb) ⟨0,hj⟩ _ (times_good b j hj hjb).differ
      (digits j) (digits_nodup j) (mem_digits j) ⟨s,hs⟩ gs W h⟩

#print axioms unique
#print axioms produce
end Weight
