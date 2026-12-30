import any_base

/-!
v0.15 §4. 各位置 i で、単独組を先に置き、その後は同じ偶奇の行に
行番号の大きい順に対を置く。逆順に名前の一意性を示す。
偶奇は絶対位置でなく (i-a)%2 を用いる。
-/
set_option autoImplicit false
namespace Greedy
variable {a b m r i p : Nat}
def gap (r : Nat) := 2*(r/2)-1
def Start (a b r i : Nat) := a ≤ i ∧ i < b ∧ (i-a)%2 = r%2
def Ends (a b r p : Nat) := 2 ≤ r ∧ Start a b r (p+gap r)
def Anchor (a b r p : Nat) := ¬ Start a b r p ∧ ¬ Ends a b r p

theorem gap_pos (hr : 2 ≤ r) : 0 < gap r := by unfold gap; omega
theorem gap_lt (hr : 2 ≤ r) : gap r < r := by unfold gap; omega

theorem ends_of_start (hma : m ≤ a) (hr : r < m) (hi : Start a b r i) (hr2 : 2 ≤ r) :
    0 < i-gap r ∧ i-gap r < i ∧ Ends a b r (i-gap r) := by
  have h := gap_pos hr2
  have hl := gap_lt hr2
  have := hi.1
  refine ⟨by omega,by omega,hr2,?_⟩
  rwa [Nat.sub_add_cancel (show gap r ≤ i by omega)]

theorem disjoint (hs : Start a b r p) (he : Ends a b r p) : False := by
  unfold Ends Start gap at *
  omega

theorem anchor_zero (hma : m ≤ a) (hr : r < m) : Anchor a b r 0 := by
  unfold Anchor Ends Start gap
  omega

theorem anchor_old (hma : m ≤ a) (hr : r < m) (hp : 0 < r) :
    Anchor a b r (a-r) := by
  unfold Anchor Ends Start gap
  omega

theorem anchor_one (hma : m ≤ a) (hr : r < m) (hm : 2 ≤ m) : Anchor a b r 1 := by
  unfold Anchor Ends Start gap
  omega

def priority (m r : Nat) := if r < 2 then m else r

/-- 大きい位置から順に、同じ位置なら priority の小さい行から順に確定する。 -/
theorem rigid (_hm : 2 ≤ m) (hma : m ≤ a) (_hab : a ≤ b) (name : Nat → Nat → Nat)
    (bound : ∀ r < m, ∀ p < b, name r p < m)
    (different : ∀ p < b, ∀ r < m, ∀ s < m, name r p = name s p → r = s)
    (fixed : ∀ r < m, ∀ p < b, ¬ Start a b r p → ¬ Ends a b r p → name r p = r)
    (same : ∀ r < m, ∀ i, Start a b r i → 2 ≤ r → name r i = name r (i-gap r)) :
    ∀ r < m, ∀ p < b, name r p = r := by
  have large : ∀ n, ∀ i, b-i = n → ∀ r < m, Start a b r i → name r i = r := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      have inner : ∀ d, ∀ r < m, priority m r = d → Start a b r i → name r i = r := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d il =>
          intro r hr hd hs
          let s := name r i
          have hs0 : s < m := bound r hr i hs.2.1
          change s = r
          by_cases he : s = r
          · exact he
          have free : ∀ p < b, name r p = s → ¬ Ends a b s p → Start a b s p := by
            intro p hp hn hne
            apply Classical.byContradiction
            intro hns
            exact he (different p hp s hs0 r hr ((fixed s hs0 p hp hns hne).trans hn.symm))
          have later : ∀ p < b, name r p = s → i < p + gap s → ¬ Ends a b s p := by
            intro p hp hn hgt hse
            have hon := ih (b-(p+gap s)) (by have := hs.2.1; omega) _ rfl s hs0 hse.2
            have heq := same s hs0 _ hse.2 hse.1
            rw [Nat.add_sub_cancel] at heq
            exact he (different p hp s hs0 r hr ((heq.symm.trans hon).trans hn.symm))
          have ss : Start a b s i := free i hs.2.1 rfl (by
            intro e
            exact later i hs.2.1 rfl (by have := gap_pos e.1; omega) e)
          have hle : d ≤ priority m s := by
            apply Nat.le_of_not_gt
            intro lt
            have eq := il _ lt s hs0 rfl ss
            exact he (different i hs.2.1 s hs0 r hr eq)
          have hp := hs.2.2
          have hq := ss.2.2
          have hr2 : 2 ≤ r := by
            unfold priority at hd hle
            split at hd <;> split at hle <;> omega
          obtain ⟨_,hlt,_⟩ := ends_of_start hma hr hs hr2
          have hn : name r (i-gap r) = s := (same r hr i hs hr2).symm
          have hltb := Nat.lt_trans hlt hs.2.1
          by_cases small : s < 2
          · have no : ¬ Ends a b s (i-gap r) := fun e => by have := e.1; omega
            have st := free _ hltb hn no
            unfold Start at st hs; unfold gap at st
            omega
          have gt : i < i-gap r + gap s := by
            simp only [priority, if_neg small, if_neg (Nat.not_lt.mpr hr2)] at hd hle
            unfold gap
            omega
          have st := free _ hltb hn (later _ hltb hn gt)
          unfold Start at st hs; unfold gap at st
          omega
      exact fun r hr => inner _ r hr rfl
  intro r hr p hp
  by_cases st : Start a b r p
  · exact large _ p rfl r hr st
  by_cases en : Ends a b r p
  · have h := same r hr _ en.2 en.1
    rw [Nat.add_sub_cancel] at h
    exact h.symm.trans (large _ _ rfl r hr en.2)
  exact fixed r hr p hp st en

#print axioms rigid
end Greedy
