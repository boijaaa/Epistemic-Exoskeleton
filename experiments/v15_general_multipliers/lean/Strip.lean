import Shapes
/-! Insert an arbitrary even number of columns at an arbitrary even cut.
    The shortest allowed old width is twice the cut minus one. In that
    case the span may equal the cut only on an even start parity. -/
namespace Strip
open Rigid
abbrev Marks := Nat → Bool
def ok (s : Marks) (a p : Nat) (g : List Nat) : Bool :=
  if g.isEmpty then s p == (p == a) else (g.filter s).length == 1
def lead (cut : Nat) (s : Marks) (g : List Nat) : Bool :=
  match g with
  | [x,y] => if x < cut ∧ cut ≤ y then s x else true
  | _ => true
def Good (b : Nat) (g : Nat → List Nat) (s : Marks) (a : Nat) : Prop :=
  a < b ∧ s a = true ∧ (∃ p, p < b ∧ s p = false) ∧ ∀ p, p < b → ok s a p (g p) = true
def SeedRow (cut b : Nat) (g : Nat → List Nat) (s : Marks) (a : Nat) : Prop :=
  Good b g s a ∧ ∀ p, p < b → lead cut s (g p) = true

def put (cut n p : Nat) := if p < cut then p else p+n
def fill (cut n t : Nat) (s : Marks) (p : Nat) : Bool :=
  if p < cut then s p else if p < cut+n then p%2 == t else s (p-n)

variable {cut b l d c n a i p : Nat} {e : List (List Nat)} {s : Marks}
theorem put_lt (n : Nat) (h : p < b) : put cut n p < b+n := by unfold put; split <;> omega
theorem put_inj {i j : Nat} : put cut n i = put cut n j ↔ i = j := by
  unfold put; split <;> split <;> omega
theorem filled (cut n t : Nat) (s : Marks) (i : Nat) : fill cut n t s (put cut n i) = s i := by
  unfold fill put
  split <;> rename_i h
  · simp [h]
  · simp [show ¬i+n < cut by omega, show ¬i+n < cut+n by omega]
theorem inside {t : Nat} (s : Marks) (hi : cut ≤ i) (hj : i < cut+n) :
    fill cut n t s i = (i%2 == t) := by simp [fill,Nat.not_lt_of_ge hi,hj]

theorem ok_map (cut n t a p : Nat) (s : Marks) (g : List Nat) :
    ok (fill cut n t s) (put cut n a) (put cut n p) (g.map (put cut n)) = ok s a p g := by
  have eq : fill cut n t s ∘ put cut n = s := funext (filled cut n t s)
  have be : (put cut n p == put cut n a) = (p == a) := by
    apply Bool.eq_iff_iff.mpr
    simp [put_inj]
  have em : (g.map (put cut n)).isEmpty = g.isEmpty := by cases g <;> rfl
  simp only [ok, em, filled, be, List.filter_map, eq, List.length_map]

def special (e : List (List Nat)) (p : Nat) : List Nat :=
  (e.find? fun g => g.contains p).getD []

theorem spec_map (cut n p : Nat) (e : List (List Nat)) :
    special (e.map (List.map (put cut n))) (put cut n p) = (special e p).map (put cut n) := by
  induction e with
  | nil => rfl
  | cons g e ih =>
    have eq : ((g.map (put cut n)).contains (put cut n p)) = (g.contains p) := by
      apply Bool.eq_iff_iff.mpr
      simp [put_inj]
    unfold special at *
    cases h : g.contains p <;> simp only [List.map_cons,List.find?_cons,eq,h,ih] <;> rfl

theorem spec_gap (hi : cut ≤ i) (hj : i < cut+n) (e : List (List Nat)) :
    special (e.map (List.map (put cut n))) i = [] := by
  have skip : ∀ g ∈ e.map (List.map (put cut n)), ¬g.contains i = true := by
    intro g hg
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
    simp
    intro p _ hp
    unfold put at hp
    split at hp <;> omega
  unfold special
  rw [List.find?_eq_none.mpr skip]; rfl

def run (b l d c i : Nat) : Prop := l ≤ i ∧ i%2 = l%2 ∧ i+d+c < b
theorem left_row (h : run b l d c i) :
    row b l d c e i = if d = 0 then [i] else [i,i+d] := by
  unfold row
  exact if_pos h

theorem fallback (h : ¬run b l d c i) (j : ¬(d ≤ i ∧ run b l d c (i-d))) :
    row b l d c e i = special e i := by
  simp only [row, run] at *
  rw [if_neg h, if_neg j]; rfl

theorem hit (s : Marks) (a p i j : Nat) :
    ok s a p [i,j] = true ↔ s i ≠ s j := by
  cases h : s i <;> cases k : s j <;> simp [ok,h,k]
theorem one (s : Marks) (a p i : Nat) :
    ok s a p [i] = true ↔ s i = true := by
  cases h : s i <;> simp [ok,h]

structure Regular (cut b l d c : Nat) : Prop where
  wide : 8 ≤ cut
  even : cut%2 = 0
  width : 2*cut ≤ b+1
  span : d+c ≤ cut
  edge : d+c < cut ∨ l%2 = 0 ∨ 2*cut ≤ b
  reach : l+d ≤ cut+1
  odd : d=0 ∨ d%2 = 1

theorem cross (H : SeedRow cut b (row b l d c e) s a)
    (hi : run b l d c i) (h : i < cut) (k : cut ≤ i+d) :
    s i = true ∧ s (i+d) = false := by
  have lt : i < b := by unfold run at hi; omega
  have t := H.2 i lt
  have u := H.1.2.2.2 i lt
  have g := left_row (e := e) hi
  rw [if_neg (show d ≠ 0 by omega)] at g
  rw [g] at t u
  simp only [lead, if_pos (And.intro h k)] at t
  rw [hit,t] at u
  exact ⟨t,by cases q : s (i+d) <;> simp_all⟩

theorem fill_pair (B : Regular cut b l d c) (ne : n%2=0) (nw : cut ≤ n)
    (H : SeedRow cut b (row b l d c e) s a)
    (hi : run (b+n) l d c i) (p : Nat) :
    ok (fill cut n (l%2) s) (put cut n a) p (if d=0 then [i] else [i,i+d]) = true := by
  obtain ⟨wide,even,w,z,edge,reach,odd⟩ := B
  unfold run at hi
  have pre (j : Nat) (hj : run b l d c j) :=
    H.1.2.2.2 j (show j<b by unfold run at hj; omega)
  by_cases left : i < cut
  · have hv : run b l d c i := by unfold run; omega
    have u := pre i hv
    rw [left_row hv] at u
    have eq : fill cut n (l%2) s i = s i := by simp [fill,left]
    split <;> rename_i h
    · rw [if_pos h,one] at u
      rw [one,eq]; exact u
    rw [if_neg h,hit] at u
    rw [hit,eq]
    by_cases j : i+d < cut
    · simpa [fill,j] using u
    rw [inside s (by omega) (by omega), (cross H hv left (by omega)).1]
    simp [show (i+d)%2 ≠ l%2 by omega]
  by_cases right : cut+n ≤ i
  · have hv : run b l d c (i-n) := by unfold run; omega
    have u := pre _ hv
    rw [left_row hv] at u
    have eq (j : Nat) (hj : i ≤ j) : fill cut n (l%2) s j = s (j-n) := by
      simp [fill, show ¬j<cut by omega,show ¬j<cut+n by omega]
    split <;> rename_i h
    · rw [if_pos h,one] at u
      rw [one,eq i (by omega)]; exact u
    rw [if_neg h,hit, show i-n+d=i+d-n by omega] at u
    rw [hit,eq i (by omega),eq (i+d) (by omega)]; exact u
  have eq : fill cut n (l%2) s i = true := by
    rw [inside s (by omega) (by omega)]; exact beq_iff_eq.mpr hi.2.1
  split <;> rename_i h
  · rw [one]; exact eq
  rw [hit,eq]
  by_cases j : i+d < cut+n
  · rw [inside s (by omega) j]
    simp [show (i+d)%2 ≠ l%2 by omega]
  have hx : run b l d c (i-n) := by unfold run; omega
  have et := (cross H hx (by omega) (by omega)).2
  rw [show i-n+d = i+d-n by omega] at et
  simp [fill,show ¬i+d<cut by omega,j,et]

theorem insert (B : Regular cut b l d c) (ne : n%2=0) (nw : cut ≤ n)
    (H : SeedRow cut b (row b l d c e) s a) :
    Good (b+n) (row (b+n) l d c (e.map (List.map (put cut n)))) (fill cut n (l%2) s) (put cut n a) := by
  obtain ⟨p,hp,hq⟩ := H.1.2.2.1
  refine ⟨put_lt (cut := cut) n H.1.1,(filled cut _ _ _ _).trans H.1.2.1,
     ⟨put cut n p,put_lt (cut := cut) n hp,(filled cut _ _ _ _).trans hq⟩,?_⟩
  intro i hi
  by_cases fst : run (b+n) l d c i
  · rw [left_row fst]; exact fill_pair B ne nw H fst i
  by_cases snd : d ≤ i ∧ run (b+n) l d c (i-d)
  · have dn : d ≠ 0 := by intro z; subst d; simp [fst] at snd
    have h := fill_pair B ne nw H snd.2 i
    rw [if_neg dn,Nat.sub_add_cancel snd.1] at h
    unfold run at fst snd
    simp only [row,if_neg fst,if_pos snd]
    exact h
  rw [fallback fst snd]
  obtain ⟨wide,even,w,z,edge,reach,odd⟩ := B
  unfold run at fst snd
  by_cases mid : cut ≤ i ∧ i < cut+n
  · rw [spec_gap mid.1 mid.2]
    have hn : i%2 ≠ l%2 := by omega
    have ha : i ≠ put cut n a := by unfold put; split <;> omega
    simp [ok,inside s mid.1 mid.2]; apply Bool.eq_iff_iff.mpr; simp [ha,hn]
  obtain ⟨j,hj,hk⟩ : ∃ j, j < b ∧ put cut n j = i := by
    by_cases q : i<cut
    · exact ⟨i, by omega,by simp [put,q]⟩
    exact ⟨i-n,by omega,by simp [put,show ¬i-n<cut by omega]; omega⟩
  have r : ¬run b l d c j := by unfold run; unfold put at hk; split at hk <;> omega
  have v : ¬(d ≤ j ∧ run b l d c (j-d)) := by
    unfold run
    unfold put at hk
    split at hk <;> omega
  rw [← hk,spec_map,ok_map,← fallback r v]
  exact H.1.2.2.2 j hj

#print axioms insert
end Strip
