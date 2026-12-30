import RigidBase

/-! Row syntax, independent of any particular multiplier. -/
namespace Rigid

def Regular (b lo d tail i : Nat) : Prop :=
  lo ≤ i ∧ i % 2 = lo % 2 ∧ i + d + tail < b

def Pair (i d : Nat) : List Nat :=
  if d = 0 then [i] else [i,i+d]

def GoodRow (F : Shape) (W : Nat → Nat → Int) (b m r : Nat) : Prop :=
  F b r 0 = [] ∧ ∀ p, p < b →
    Safe F b r p ∧ (F b r p ≠ [] → Cheapest W m r (F b r p))

theorem row_ok {b lo d tail r m : Nat} {e : List (List Nat)}
    {W : Nat → Nat → Int} {F : Shape}
    (frm : F b r = row b lo d tail e)
    (pos : 0 < lo)
    (par : d = 0 ∨ d % 2 = 1)
    (cheap : ∀ i, Regular b lo d tail i → Cheapest W m r (Pair i d))
    (edge : ∀ g ∈ e, g.Nodup ∧ Cheapest W m r g ∧
      ∀ q ∈ g, 0 < q ∧ q < b ∧ F b r q = g) :
    GoodRow F W b m r := by
  have first (i) (hi : Regular b lo d tail i) : F b r i = Pair i d := by
    rw [frm]
    unfold row
    exact if_pos hi
  have last (i) (hi : Regular b lo d tail i) : F b r (i+d) = Pair i d := by
    by_cases hd : d = 0
    · rw [hd, Nat.add_zero]
      simpa [hd] using first i hi
    have ho := par.resolve_left hd
    have wrong : (i+d)%2 ≠ lo%2 := by
      have hp := hi.2.1
      omega
    rw [frm]
    simp only [row,wrong, false_and, and_false, if_false, Nat.le_add_left, true_and,
      Nat.add_sub_cancel,Pair,hd]
    exact if_pos hi
  have all (i) (hi : Regular b lo d tail i) : (Pair i d).Nodup ∧ Cheapest W m r (Pair i d) ∧
      ∀ q ∈ Pair i d, 0 < q ∧ q < b ∧ F b r q = Pair i d := by
    have u := hi.1
    have v := hi.2.2
    refine ⟨?_, cheap i hi, ?_⟩
    · by_cases h : d = 0
      · simp [Pair,h]
      · simp [Pair,h]
    · intro q hq
      have : q = i ∨ q = i+d := by
        unfold Pair at hq
        split at hq <;> simp at hq <;> omega
      rcases this with rfl|rfl
      · exact ⟨by omega,by omega,first _ hi⟩
      · exact ⟨by omega,by omega,last _ hi⟩
  have which (p : Nat) : F b r p = [] ∨
      (p ∈ F b r p ∧ (F b r p).Nodup ∧ Cheapest W m r (F b r p) ∧
      ∀ q ∈ F b r p, 0 < q ∧ q < b ∧ F b r q = F b r p) := by
    by_cases a : Regular b lo d tail p
    · right
      rw [first _ a]
      exact ⟨by unfold Pair; split <;> simp,all _ a⟩
    by_cases c : d ≤ p ∧ Regular b lo d tail (p-d)
    · right
      have v : p-d+d = p := Nat.sub_add_cancel c.1
      have h := last _ c.2
      rw [v] at h
      rw [h]
      refine ⟨?_,all _ c.2⟩
      unfold Pair
      split
      · exact List.mem_cons.mpr (Or.inl (by omega))
      · rw [v]; simp
    have eq : F b r p = (e.find? fun g => g.contains p).getD [] := by
      rw [frm]
      unfold Regular at a c
      simp only [row,a,c,if_false]
    cases he : e.find? (fun g => g.contains p) with
    | none => rw [eq,he]; exact Or.inl rfl
    | some g =>
      right
      rw [eq,he]
      exact ⟨by simpa using (List.find?_some he),edge _ (List.mem_of_find?_eq_some he)⟩
  constructor
  · rcases which 0 with h|⟨h,_,_,h'⟩
    · exact h
    · exact False.elim (Nat.lt_irrefl _ (h' _ h).1)
  · intro p _
    rcases which p with h|⟨h,nd,lt,good⟩
    · simp [Safe,h]
    · exact ⟨⟨nd, Or.inr h, fun q hq => (good q hq).2⟩,fun _ => lt⟩
end Rigid
