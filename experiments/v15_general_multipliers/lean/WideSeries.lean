import WideData
import EvenSmall

/-! The upper bound of §7. All geometry, rigidity, balancing and passage
    from the finite table to every base are independent of the truth of
    any particular Boolean certificate. -/
namespace Wide
open Rigid Strip Multiplication

variable {m a b k : Nat}

def count (b m : Nat) := m*(b/2)+3-loss m b
def upper (b m : Nat) := 1+2*m*b-count b m

theorem valid (hm : 9 ≤ m) (hb : m < b) (par : b%2=a%2) : Valid (family m a) b m := by
  unfold family
  split
  · exact valid_even_all hm hb (by omega)
  · apply submatrix (M := m) (F := OddStrip.family) _ (perm m) perm_lt perm_inj
    have base : b=2*(b/2)+1 := by omega
    exact (show Valid OddStrip.family (2*(b/2)+1) m from
      OddStrip.family_valid hm (by omega)) |> fun h => by rwa [←base] at h

theorem stretch (hm : 9 ≤ m) (lo : first m ≤ a) :
    ∃ t, StretchAt (gap m) (family m a) a m t := by
  obtain ⟨w,e,_,c⟩ := bounds hm
  unfold first at lo
  unfold family
  split
  · exact ⟨_, evGrow (by omega) w e c⟩
  · exact ⟨_, restrictAt (odd_growth w e (by omega) c) (perm m) perm_lt⟩

theorem step {v : Array Nat} (hm : 9 ≤ m) (ha : m < a)
    (ok : test m a v = true) (allow : k = 0 ∨ first m ≤ a) :
    ∃ x, x.length = upper (a+m*(2*k)) m ∧
      EnoughByAnswer (times (a+m*(2*k)) m (by omega) (by omega)) ⟨0,by omega⟩ x := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨_,len⟩,cert⟩ := ok
  have S := partsAt cert
  have p : (a+m*(2*k))%2 = a%2 := by rw [Nat.mul_left_comm];omega
  have sz : count (a+m*(2*k)) m = v[2]?.getD 0+m*(m*k) := by
    have e : loss m (a+m*(2*k)) = loss m a := by unfold loss;rw [p]
    have q : (a+m*(2*k))/2 = a/2+m*k := by rw [Nat.mul_left_comm];omega
    rw [count,e,q,Nat.mul_add];omega
  rw [upper,sz]
  have good := valid hm (show m < a+m*(2*k) by omega) p
  rcases allow with rfl|lo
  · simp only [Nat.mul_zero,Nat.add_zero] at *
    exact Strip.base (by omega) (by omega) S good
  · rw [if_pos lo] at S
    obtain ⟨_,e,small,_⟩ := bounds hm
    obtain ⟨t,g⟩ := stretch hm lo
    apply seriesAt (by omega) (by omega) (by omega) e S g k _ good
    by_cases z : k=0
    · exact Or.inl z
    · exact Or.inr (Nat.le_trans small (Nat.le_mul_of_pos_right _ (by omega)))

/-- Each multiplier has a consecutive block of base cases followed by
    exactly 2m residue classes. A wrong offset cannot certify a missing
    base, because the checker compares the two index fields as well. -/
def offset : Nat → Nat
  | 0 => 0
  | j+1 => offset j + (if j<9 then 0 else first j+2*j-(j+1))

def lookup (lines : Array String) (m a : Nat) :=
  parse (lines[offset m + (a-(m+1))]?.getD "")

def checkAll (lines : Array String) : Bool :=
  allBelow 41 fun m => decide (m < 9) ||
    allBelow (first m + 2*m) fun a => decide (a ≤ m) || test m a (lookup lines m a)

theorem all_bases {lines : Array String} (verified : checkAll lines = true)
    (hm : 9 ≤ m) (cap : m ≤ 40) (hb : m < b) :
    ∃ x, x.length = upper b m ∧
      EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ x := by
  have ok (a : Nat) (lo : m<a) (hi : a < first m+2*m) :
      test m a (lookup lines m a) = true := by
    have h := allBelow_iff.mp verified m (by omega)
    simp only [decide_eq_false (by omega : ¬ m < 9),Bool.false_or] at h
    have h' := allBelow_iff.mp h a hi
    simpa only [decide_eq_false (by omega : ¬ a ≤ m),Bool.false_or] using h'
  by_cases low : b<first m
  · simpa using step (k := 0) hm hb (ok b hb (by omega)) (Or.inl rfl)
  let a := first m + (b-first m)%(2*m)
  let k := (b-first m)/(2*m)
  have low' : first m ≤ a := by unfold a;omega
  have ha : m<a := by have := bounds hm;unfold first at low';omega
  have hi : a < first m + 2*m := Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) _
  have e : a+m*(2*k) = b := by
    unfold a k
    rw [←Nat.mul_assoc,Nat.mul_comm m 2]
    have := Nat.mod_add_div (b-first m) (2*m)
    omega
  have out := step (k := k) hm ha (ok a ha hi) (Or.inr low')
  suffices ∀ B, (h : m < B) → a+m*(2*k) = B → ∃ x, x.length = upper B m ∧
      EnoughByAnswer (times B m (by omega) (Nat.le_of_lt h)) ⟨0,by omega⟩ x from this b hb e
  intro B _ eq
  subst B
  exact out

#print axioms valid
#print axioms stretch
#print axioms step
#print axioms all_bases
end Wide
