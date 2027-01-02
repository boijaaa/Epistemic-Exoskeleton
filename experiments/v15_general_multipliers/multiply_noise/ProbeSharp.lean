import SmallProbe

namespace Multiply.ExactTest
namespace Delay
variable {b m e : Nat}

/-- The last row (m−1,b−1) is changed to jump down by b^e.
    The output table and every other transition are unchanged. -/
def top {n : Nat} (h : 2 ≤ n) : Fin n := ⟨n-1,by omega⟩
def low (hm : 2 ≤ m) (b e : Nat) : Fin m := ⟨m-1-b^e,by omega⟩

def rival (hb : 2 ≤ b) (hm : 2 ≤ m) (e : Nat) : Machine b m where
  out := (machine hb hm).out
  step s x := if s=top hm ∧ x=top hb then low hm b e else (machine hb hm).step s x

theorem loop (hb : 2 ≤ b) (hm : 2 ≤ m) :
    (machine hb hm).step (top hm) (top hb) = top hm := by
  apply Fin.ext
  change (m*(b-1)+(m-1))/b = m-1
  have a := Nat.mul_le_mul_left m hb
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_sub_right_distrib,Nat.one_mul];omega
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)];omega

/-- A gap b^j is invisible for the following j digits. During this time
    the candidate's carry is strictly smaller and cannot take the changed row. -/
private theorem hidden (hb : 2 ≤ b) (hm : 2 ≤ m) (e j : Nat)
    (s t : Fin m) (st : s.val = t.val + b^j) (w : List (Fin b)) (len : w.length ≤ j) :
    run (rival hb hm e) t w = run (machine hb hm) s w := by
  induction w generalizing j s t with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons] at len
    cases j with
    | zero => omega
    | succ j =>
      have ne : t ≠ top hm := by
        have q : 0 < b^(j+1) := Nat.pow_pos (by omega)
        intro he;rw [he] at st;unfold top at st;dsimp at st;omega
      have expr : m*x.val + s.val = (m*x.val + t.val) + b*b^j := by
        rw [st,Nat.add_assoc,Nat.pow_succ']
      have out : (rival hb hm e).out t x = (machine hb hm).out s x := by
        apply Fin.ext
        change (m*x.val+t.val)%b = (m*x.val+s.val)%b
        rw [expr,Nat.add_mul_mod_self_left]
      have step : ((machine hb hm).step s x).val = ((rival hb hm e).step t x).val + b^j := by
        simp only [rival,ne,false_and,if_false,machine]
        rw [expr,Nat.add_mul_div_left _ _ (by omega : 0<b)]
      rw [run,run.eq_2 (machine hb hm),out,ih j _ _ step (by omega)]

theorem first (hb : 2 ≤ b) (hm : 2 ≤ m) (lo : b^e < m)
    (s : Fin m) (w : List (Fin b)) (len : w.length ≤ e+1) :
    run (rival hb hm e) s w = run (machine hb hm) s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons] at len
    rw [run,run.eq_2 (machine hb hm)]
    apply congrArg (List.cons ((machine hb hm).out s x))
    by_cases h : s = top hm ∧ x = top hb
    · rcases h with ⟨rfl,rfl⟩
      have st : (top hm).val = (low hm b e).val + b^e := by
        simp only [top,low];omega
      rw [loop,show (rival hb hm e).step (top hm) (top hb) = low hm b e by simp [rival]]
      exact hidden hb hm e e _ _ st w (by omega)
    · rw [show (rival hb hm e).step s x = (machine hb hm).step s x by simp [rival,h]]
      exact ih _ (by omega)

private theorem contract (hb : 2 ≤ b) (hm : 2 ≤ m) (s : Fin m) (x : Fin b) :
    m - s.val ≤ b * (m - ((machine hb hm).step s x).val) := by
  have bound := Nat.mul_le_mul_left m x.isLt
  change m*(x.val+1) ≤ m*b at bound
  rw [Nat.mul_succ,Nat.mul_comm m b] at bound
  have q := Nat.div_add_mod (m*x.val+s.val) b
  change m - s.val ≤ b*(m-(m*x.val+s.val)/b)
  rw [Nat.mul_sub_left_distrib]
  omega

/-- If there is a remaining distance of more than b^j to the upper edge,
    the changed row cannot be used in the next j+1 positions. -/
private theorem early (hb : 2 ≤ b) (hm : 2 ≤ m) (lo : b^e < m)
    (j : Nat) (s : Fin m) (far : b^j < m - s.val)
    (w : List (Fin b)) (len : w.length ≤ (j+1)+(e+1)) :
    run (rival hb hm e) s w = run (machine hb hm) s w := by
  induction j generalizing s w with
  | zero =>
    cases w with
    | nil => rfl
    | cons x w =>
      have ne : s ≠ top hm := by
        intro he;rw [he,Nat.pow_zero] at far;unfold top at far;dsimp at far;omega
      rw [List.length_cons] at len
      rw [run,run.eq_2 (machine hb hm)]
      rw [show (rival hb hm e).step s x = (machine hb hm).step s x by simp [rival,ne]]
      rw [first hb hm lo _ w (by omega)]
      rfl
  | succ j ih =>
    cases w with
    | nil => rfl
    | cons x w =>
      have ne : s ≠ top hm := by
        have q : 0 < b^(j+1) := Nat.pow_pos (by omega)
        intro he;rw [he] at far;unfold top at far;dsimp at far;omega
      have next : b^j < m - ((machine hb hm).step s x).val := by
        apply Nat.lt_of_not_ge;intro le
        have a := Nat.mul_le_mul_left b le
        have q := contract hb hm s x
        rw [Nat.pow_succ'] at far
        omega
      rw [List.length_cons] at len
      rw [run,run.eq_2 (machine hb hm)]
      rw [show (rival hb hm e).step s x = (machine hb hm).step s x by simp [rival,ne]]
      rw [ih _ next w (by omega)]
      rfl

theorem agrees (hb : 2 ≤ b) (hm : 2 ≤ m) (lo : b^e < m)
    (w : List (Fin b)) (len : w.length ≤ 2*(e+1)) :
    run (rival hb hm e) ⟨0,by omega⟩ w = run (machine hb hm) ⟨0,by omega⟩ w :=
  early hb hm lo e _ (by simpa using lo) w (by omega)

theorem differs (hb : 2 ≤ b) (hm : 2 ≤ m) (lo : b^e < m) (hi : m ≤ b^(e+1)) :
    ¬ alike (machine hb hm) (rival hb hm e) ⟨0,by omega⟩ ⟨0,by omega⟩ := by
  intro h
  have uniq (s t : Fin m) (q : alike (machine hb hm) (rival hb hm e) s t) : s=t := by
    let w := List.replicate (e+1) (⟨0,by omega⟩ : Fin b)
    apply wideSeparate hb hm w (by simpa [w] using hi)
    rw [←q w]
    exact first hb hm lo _ w (by simp [w])
  obtain ⟨c,q⟩ := wideLift hb hm (rival hb hm e) _ _ h (top hm)
  rw [uniq _ _ q] at q
  have neq : (machine hb hm).step (top hm) (top hb) = (rival hb hm e).step (top hm) (top hb) :=
    uniq _ _ (wideAfter q [top hb])
  rw [loop,show (rival hb hm e).step (top hm) (top hb) = low hm b e by simp [rival]] at neq
  have u := congrArg Fin.val neq
  simp only [top,low] at u
  have pos : 0 < b^e := Nat.pow_pos (by omega)
  omega
end Delay

/-- The smallest length sufficient to compare the true multiplier against
    every m-state machine using *all* words of at most this length. This is
    a different quantity from the length of a single noisy teaching word. -/
theorem probeSharp (hb : 2 ≤ b) (hm : 2 ≤ m) (e n : Nat) (lo : b^e < m) (hi : m ≤ b^(e+1)) :
    (∀ N : Machine b m,
      (∀ w, w.length ≤ n → run N ⟨0,by omega⟩ w = run (machine hb hm) ⟨0,by omega⟩ w) →
      alike (machine hb hm) N ⟨0,by omega⟩ ⟨0,by omega⟩) ↔ 2*(e+1)+1 ≤ n := by
  constructor
  · intro h;apply Nat.le_of_not_gt;intro lt
    exact Delay.differs hb hm lo hi (h _ (fun w hw => Delay.agrees hb hm lo w (by omega)))
  · intro hn N h
    exact (short_iff hb hm (e+1) hi N).mp (fun w hw => h w (Nat.le_trans hw hn))

#print axioms probeSharp
end Multiply.ExactTest
