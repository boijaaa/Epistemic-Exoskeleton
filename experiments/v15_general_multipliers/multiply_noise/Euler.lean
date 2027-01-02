import Std
set_option linter.unusedSectionVars false
-- boijaaa/Epistemic-Exoskeleton, experiments/v14_elementary_my_dear/any_base.lean
namespace Recipe
section Euler
variable {α V : Type} (src dst : α → V)

/-- 矢印の列 `l` が、`x` から `y` まで順につながっている -/
def Path : V → List α → V → Prop
  | x, [], y => x = y
  | x, a :: l, y => src a = x ∧ Path (dst a) l y

variable {src dst}
theorem path_append {x y z : V} {l m : List α} : Path src dst x l y → Path src dst y m z → Path src dst x (l ++ m) z := by
  induction l generalizing x with
  | nil => intro h; cases h; exact id
  | cons a l ih => intro h hm; exact ⟨h.1, ih h.2 hm⟩

theorem path_split {x z : V} {l m : List α} : Path src dst x (l ++ m) z → ∃ y, Path src dst x l y ∧ Path src dst y m z := by
  induction l generalizing x with
  | nil => intro h; exact ⟨x, rfl, h⟩
  | cons a l ih => intro h; obtain ⟨y, h1, h2⟩ := ih h.2; exact ⟨y, ⟨h.1, h1⟩, h2⟩

variable [DecidableEq V] [DecidableEq α]

theorem path_count {x y : V} {l : List α} (h : Path src dst x l y) (v : V) :
    (l.map src).count v + (if y = v then 1 else 0) = (l.map dst).count v + (if x = v then 1 else 0) := by
  induction l generalizing x with
  | nil => cases h; simp
  | cons a l ih =>
    have h1 := ih h.2
    have h0 := h.1
    subst h0
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    omega

theorem mem_of_count_pos {f : α → V} {l : List α} {v : V} (h : 0 < (l.map f).count v) : ∃ a ∈ l, f a = v := by
  have := List.count_pos_iff.mp h
  obtain ⟨a, h1, h2⟩ := List.mem_map.mp this
  exact ⟨a, h1, h2⟩

theorem count_pos_of_mem {f : α → V} {l : List α} {a : α} (h : a ∈ l) : 0 < (l.map f).count (f a) :=
  List.count_pos_iff.mpr (List.mem_map_of_mem f h)

/-- 出入りのつり合った矢印の集まりでは、行ける所まで行くと、始めの点に戻る -/
theorem cycle (R : List α) (bal : ∀ v, (R.map src).count v = (R.map dst).count v) (z : V) :
    ∀ (N : Nat) (C R' : List α) (y : V), R'.length ≤ N → (C ++ R').Perm R → C ≠ [] → Path src dst z C y →
      ∃ C' R'', C' ≠ [] ∧ (C' ++ R'').Perm R ∧ Path src dst z C' z := by
  intro N
  induction N with
  | zero =>
    intro C R' y hN hp hC hP
    have : R' = [] := List.length_eq_zero.mp (by omega)
    subst this
    refine ⟨C, [], hC, hp, ?_⟩
    have h1 := path_count hP y
    have h2 := bal y
    have h3 := (hp.map src).count_eq y
    have h4 := (hp.map dst).count_eq y
    rw [List.append_nil] at h3 h4
    by_cases h : z = y
    · subst h; exact hP
    · rw [if_pos rfl, if_neg h] at h1; omega
  | succ N ih =>
    intro C R' y hN hp hC hP
    by_cases h : z = y
    · subst h; exact ⟨C, R', hC, hp, hP⟩
    · have h1 := path_count hP y
      have h2 := bal y
      have h3 := (hp.map src).count_eq y
      have h4 := (hp.map dst).count_eq y
      rw [List.map_append, List.count_append] at h3 h4
      rw [if_pos rfl, if_neg h] at h1
      obtain ⟨a, ha, hay⟩ := mem_of_count_pos (f := src) (l := R') (v := y) (by omega)
      have hp1 := List.perm_cons_erase ha
      refine ih (C ++ [a]) (R'.erase a) (dst a) ?_ ?_ (by simp) (path_append hP ⟨hay, rfl⟩)
      · have := List.length_erase_of_mem ha
        have := List.length_pos_of_mem ha
        omega
      · rw [List.append_assoc]
        exact ((hp1.symm).append_left C).trans hp

theorem extend (A : List α) (bal : ∀ v, (A.map src).count v = (A.map dst).count v) (o : V) (rank : V → Nat)
    (down : ∀ a ∈ A, src a ≠ o → ∃ a' ∈ A, src a' = src a ∧ rank (dst a') < rank (src a)) :
    ∀ (N : Nat) (L R : List α), R.length ≤ N → (L ++ R).Perm A → Path src dst o L o →
      ∃ L', L'.Perm A ∧ Path src dst o L' o := by
  intro N
  induction N with
  | zero =>
    intro L R hN hp hP
    have : R = [] := List.length_eq_zero.mp (by omega)
    subst this
    rw [List.append_nil] at hp
    exact ⟨L, hp, hP⟩
  | succ N ih =>
    intro L R hN hp hP
    match hR : R with
    | [] => rw [List.append_nil] at hp; exact ⟨L, hp, hP⟩
    | a0 :: R0 =>
    rw [← hR] at hN hp
    have balR : ∀ v, (R.map src).count v = (R.map dst).count v := by
      intro v
      have h1 := path_count hP v
      have h2 := bal v
      have h3 := (hp.map src).count_eq v
      have h4 := (hp.map dst).count_eq v
      rw [List.map_append, List.count_append] at h3 h4
      omega
    -- まだ使っていない矢印で、道の上の点から出るもの
    have key : ∀ (k : Nat) (a : α), a ∈ R → rank (src a) ≤ k →
        ∃ a' ∈ R, ∃ L1 L2, L = L1 ++ L2 ∧ Path src dst o L1 (src a') ∧ Path src dst (src a') L2 o := by
      intro k
      induction k with
      | zero =>
        intro a ha hk
        by_cases h0 : src a = o
        · exact ⟨a, ha, [], L, rfl, h0.symm, by rw [h0]; exact hP⟩
        · obtain ⟨a', _, _, h⟩ := down a (hp.subset (List.mem_append_right _ ha)) h0
          omega
      | succ k ihk =>
        intro a ha hk
        by_cases h0 : src a = o
        · exact ⟨a, ha, [], L, rfl, h0.symm, by rw [h0]; exact hP⟩
        · obtain ⟨a', h1, h2, h3⟩ := down a (hp.subset (List.mem_append_right _ ha)) h0
          rcases List.mem_append.mp (hp.symm.subset h1) with h4 | h4
          · obtain ⟨L1, L2, h5⟩ := List.append_of_mem h4
            rw [h5] at hP
            obtain ⟨y, h6, h7⟩ := path_split hP
            have h8 := h7.1
            rw [h2] at h8
            subst h8
            exact ⟨a, ha, L1, a' :: L2, h5, h6, h7⟩
          · have h5 := count_pos_of_mem (f := dst) h4
            rw [← balR] at h5
            obtain ⟨a'', h6, h7⟩ := mem_of_count_pos h5
            exact ihk a'' h6 (by rw [h7]; omega)
    obtain ⟨a, ha, L1, L2, hL, h1, h2⟩ := key _ a0 (by rw [hR]; exact List.mem_cons_self _ _) (Nat.le_refl _)
    obtain ⟨C, R', hC, hp', hCP⟩ := cycle R balR (src a) (R.erase a).length [a] (R.erase a) (dst a) (Nat.le_refl _)
      (List.perm_cons_erase ha).symm (by simp) ⟨rfl, rfl⟩
    refine ih (L1 ++ (C ++ L2)) R' ?_ ?_ (path_append h1 (path_append hCP h2))
    · have h3 := hp'.length_eq
      rw [List.length_append] at h3
      have : 0 < C.length := List.length_pos.mpr hC
      omega
    · refine List.Perm.trans ?_ hp
      rw [hL]
      rw [List.append_assoc, List.append_assoc, List.append_assoc]
      refine List.Perm.append_left L1 ?_
      refine List.Perm.trans ?_ (List.Perm.append_left L2 hp')
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right R'

/-- **一筆書き**。出入りがつり合っていて、どの点からも始点 `o` へ近づける矢印があれば、全部を1回ずつ通って戻れる -/
theorem euler (A : List α) (bal : ∀ v, (A.map src).count v = (A.map dst).count v) (o : V) (rank : V → Nat)
    (down : ∀ a ∈ A, src a ≠ o → ∃ a' ∈ A, src a' = src a ∧ rank (dst a') < rank (src a)) :
    ∃ L, L.Perm A ∧ Path src dst o L o :=
  extend A bal o rank down _ [] A (Nat.le_refl _) (List.Perm.refl _) rfl
end Euler
