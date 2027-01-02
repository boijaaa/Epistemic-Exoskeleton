import Encoding
namespace Multiply

def grouped {b m : Nat} (hb : 2 ≤ b) (d : Nat) (M : Machine b m) : Machine (b^d) m where
  out c x := pack b d hb (run M c (digits b d hb x))
  step c x := endAt M c (digits b d hb x)

def ungroup {b : Nat} (hb : 2 ≤ b) (d : Nat) (w : List (Fin (b^d))) :=
  w.bind (digits b d hb)

theorem ungroupLen {b d : Nat} (hb : 2 ≤ b) (w : List (Fin (b^d))) :
    (ungroup hb d w).length=w.length*d := by
  induction w with
  | nil => simp [ungroup]
  | cons x w ih =>
    unfold ungroup at *
    rw [List.bind_cons,List.length_append,digitsLength,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem zeroDistance {b : Nat} (w v : List (Fin b)) (h : distance w v = 0) : w=v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all [distance]
  | cons x w ih =>
    cases v with
    | nil => simp [distance] at h
    | cons y v =>
      rw [distance] at h
      have eq : x=y := by split at h <;> first | assumption | omega
      rw [eq,ih v (by omega)]

/-- A single mismatched block accounts for at least one mismatched digit. -/
theorem blockGap {b m d : Nat} (hb : 2 ≤ b) (M N : Machine b m) (s t : Fin m)
    (w : List (Fin (b^d))) :
    gap (grouped hb d M) (grouped hb d N) s t w ≤ gap M N s t (ungroup hb d w) := by
  induction w generalizing s t with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    let a := digits b d hb x
    let u := run N t a
    let v := run M s a
    have z : (if pack b d hb u = pack b d hb v then 0 else 1) ≤ gap M N s t a := by
      change _ ≤ distance u v
      by_cases h : distance u v=0
      · rw [zeroDistance u v h,if_pos rfl]; omega
      split <;> omega
    change gap (grouped hb d M) (grouped hb d N) (endAt M s a) (endAt N t a) w +
      (if pack b d hb u = pack b d hb v then 0 else 1) ≤ gap M N s t (a++ungroup hb d w)
    rw [gap_append,Nat.add_comm]
    exact Nat.add_le_add z (ih _ _)

private theorem runSplit {b m : Nat} (M : Machine b m) (s : Fin m) (w v : List (Fin b)) :
    run M s (w++v) = run M s w ++ run M (endAt M s w) v := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih => exact congrArg (List.cons (M.out s x)) (ih (M.step s x))

private theorem alikeBlock {b m d : Nat} (hb : 2 ≤ b) (M N : Machine b m) (s t : Fin m)
    (h : alike (grouped hb d M) (grouped hb d N) s t)
    (w : List (Fin b)) (lw : w.length=d) :
    run N t w = run M s w ∧
    alike (grouped hb d M) (grouped hb d N) (endAt M s w) (endAt N t w) := by
  have step (u : List (Fin (b^d))) := List.cons.inj (h (pack b d hb w::u))
  constructor
  · have eq : pack b d hb (run N t (digits b d hb (pack b d hb w))) =
        pack b d hb (run M s (digits b d hb (pack b d hb w))) := (step []).1
    rw [unpack b d hb w lw] at eq
    have q := congrArg (digits b d hb) eq
    rw [unpack _ _ _ _ (by rw [len,lw]),unpack _ _ _ _ (by rw [len,lw])] at q
    exact q
  · intro u
    have q : run (grouped hb d N) (endAt N t (digits b d hb (pack b d hb w))) u =
      run (grouped hb d M) (endAt M s (digits b d hb (pack b d hb w))) u := (step u).2
    rw [unpack b d hb w lw] at q
    exact q

/-- Agreement on complete blocks determines all finite words. The final
    incomplete block may be padded and the extra output digits discarded. -/
theorem ungroupAlike {b m d : Nat} (hb : 2 ≤ b) (hd : 1 ≤ d) (M N : Machine b m)
    (s t : Fin m) (h : alike (grouped hb d M) (grouped hb d N) s t) :
    alike M N s t := by
  intro w
  suffices ∀ n, w.length ≤ n → run N t w = run M s w from this _ (Nat.le_refl _)
  intro n
  induction n generalizing w s t with
  | zero =>
    intro l
    have e := List.length_eq_zero.mp (Nat.eq_zero_of_le_zero l)
    subst w;rfl
  | succ n ih =>
    intro l
    by_cases full : d ≤ w.length
    · obtain ⟨a,f⟩ := alikeBlock hb M N s t h (w.take d) (by simp [Nat.min_eq_left full])
      have v := ih _ _ f (w.drop d) (by rw [List.length_drop];omega)
      have eq : run N t (w.take d ++ w.drop d) = run M s (w.take d ++ w.drop d) := by
        rw [runSplit,runSplit,a,v]
      rw [List.take_append_drop] at eq
      exact eq
    · let pad := List.replicate (d-w.length) (⟨0,by omega⟩ : Fin b)
      have eq := (alikeBlock hb M N s t h (w++pad)
        (by simp only [List.length_append,pad,List.length_replicate];omega)).1
      rw [runSplit,runSplit] at eq
      have q := congrArg (List.take w.length) eq
      simpa only [List.take_append_of_le_length (show w.length ≤ (run N t w).length by rw [len];omega),
        List.take_append_of_le_length (show w.length ≤ (run M s w).length by rw [len];omega),
        List.take_of_length_le (show (run N t w).length ≤ w.length by rw [len];omega),
        List.take_of_length_le (show (run M s w).length ≤ w.length by rw [len];omega)] using q

#print axioms ungroupLen
#print axioms blockGap
#print axioms ungroupAlike
end Multiply
