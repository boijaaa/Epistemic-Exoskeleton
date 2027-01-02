import WideReach

namespace Multiply.ExactTest
variable {b m : Nat}

/-- Compare machines using one test per row, after recovering the state labels.
    Probe a state with zero digits and interpret its response least-significant first. -/
def zeroValue (hb : 2 ≤ b) (N : Machine b m) : Nat → Fin m → Nat
  | 0, _ => 0
  | d+1, s =>
    let x : Fin b := ⟨0,by omega⟩
    b * zeroValue hb N d (N.step s x) + (N.out s x).val

theorem zeroValue_eq (hb : 2 ≤ b) (hm : 2 ≤ m) (N : Machine b m)
    (d : Nat) (c s : Fin m) (small : c.val < b^d)
    (h : alike (machine hb hm) N c s) : zeroValue hb N d s = c.val := by
  induction d generalizing c s with
  | zero => simp only [Nat.pow_zero] at small; simp only [zeroValue]; omega
  | succ d ih =>
    let x : Fin b := ⟨0,by omega⟩
    have out : N.out s x = (machine hb hm).out c x := (List.cons.inj (h [x])).1
    have stat : ((machine hb hm).step c x).val = c.val/b := by simp [machine,x]
    have bound : ((machine hb hm).step c x).val < b^d := by
      rw [stat,Nat.div_lt_iff_lt_mul (by omega : 0<b)]
      rwa [Nat.pow_succ] at small
    have q := ih _ (N.step s x) bound (wideAfter h [x])
    change b * zeroValue hb N d (N.step s x) + (N.out s x).val = c.val
    rw [q,stat,out]
    simpa [machine,x] using Nat.div_add_mod c.val b

/-- A default value makes the test total even for malformed output signatures. -/
def decode (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (N : Machine b m) (s : Fin m) : Fin m :=
  let a := zeroValue hb N d s
  if h : a < m then ⟨a,h⟩ else ⟨0,by omega⟩

theorem decode_eq (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d)
    (N : Machine b m) (c s : Fin m) (h : alike (machine hb hm) N c s) :
    decode hb hm d N s = c := by
  simp [decode,zeroValue_eq hb hm N d c s (Nat.lt_of_lt_of_le c.isLt big) h,c.isLt]

/-- f maps the candidate's states to genuine carries. -/
def preserves (M N : Machine b m) (z : Fin m) (f : Fin m → Fin m) : Prop :=
  f z=z ∧ ∀ s x, N.out s x = M.out (f s) x ∧ f (N.step s x) = M.step (f s) x

theorem preservesRun (M N : Machine b m) (z : Fin m) (f : Fin m → Fin m)
    (p : preserves M N z f) (s : Fin m) : alike M N (f s) s := by
  intro w
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    rw [run,run.eq_2 M,ih,(p.2 s x).1,(p.2 s x).2]

theorem preservesAlike (M N : Machine b m) (z : Fin m) (f : Fin m → Fin m)
    (p : preserves M N z f) : alike M N z z := by
  have h := preservesRun M N z f p z
  rwa [p.1] at h

theorem decode_preserves (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d)
    (N : Machine b m) (z : Fin m) (h : alike (machine hb hm) N z z) :
    preserves (machine hb hm) N z (decode hb hm d N) := by
  refine ⟨decode_eq hb hm d big N z z h, ?_⟩
  intro s x
  obtain ⟨c,g⟩ := wideLift hb hm N z z h s
  rw [decode_eq hb hm d big N c s g]
  exact ⟨(List.cons.inj (g [x])).1, decode_eq hb hm d big N _ _ (wideAfter g [x])⟩

/-- Because every real carry is reachable and both machines have m states, any
    label map passing the local checks is automatically a bijection. -/
theorem bijective (hb : 2 ≤ b) (hm : 2 ≤ m) (N : Machine b m) (z : Fin m)
    (f : Fin m → Fin m) (p : preserves (machine hb hm) N z f) :
    (∀ c, ∃ s, f s = c) ∧ (∀ s t, f s=f t → s=t) := by
  have commute (w) (s) : f (endAt N s w) = endAt (machine hb hm) (f s) w := by
    induction w generalizing s with
    | nil => rfl
    | cons x w ih => rw [endAt,endAt.eq_2 (machine hb hm),ih,(p.2 s x).2]
  have onto (c) : ∃ s, f s = c := by
    obtain ⟨w,hw⟩ := wideReach hb hm z c
    exact ⟨endAt N z w,by rw [commute,p.1,hw]⟩
  let g := fun c => Classical.choose (onto c)
  have inv (c) : f (g c) = c := Classical.choose_spec (onto c)
  have inj (c d) (h : g c=g d) : c=d := by
    have q := congrArg f h
    rwa [inv,inv] at q
  refine ⟨onto,?_⟩
  intro s t
  obtain ⟨c,rfl⟩ := full g inj s
  obtain ⟨d,rfl⟩ := full g inj t
  rw [inv,inv]
  exact congrArg g

/-- First d with b^d ≥ m. The fallback d=m is always valid for b≥2. -/
def probeLength (b m : Nat) := ((List.range m).find? (fun d => decide (m ≤ b^d))).getD m

theorem probe_bound (hb : 2 ≤ b) (m : Nat) : m ≤ b^(probeLength b m) := by
  unfold probeLength
  cases h : (List.range m).find? (fun d => decide (m ≤ b^d)) with
  | none => exact Nat.le_of_lt (widePow hb m)
  | some d =>
    have v := List.find?_some h
    exact of_decide_eq_true v

def same (hb : 2 ≤ b) (hm : 2 ≤ m) (N : Machine b m) : Bool :=
  let f := decode hb hm (probeLength b m) N
  let z : Fin m := ⟨0,by omega⟩
  let M := machine hb hm
  decide (f z=z ∧ ∀ s x, N.out s x = M.out (f s) x ∧ f (N.step s x) = M.step (f s) x)

theorem same_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (N : Machine b m) :
    same hb hm N = true ↔ alike (machine hb hm) N ⟨0,by omega⟩ ⟨0,by omega⟩ := by
  simp only [same,decide_eq_true_eq]
  exact ⟨preservesAlike _ _ _ (decode hb hm _ N),
    decode_preserves hb hm _ (probe_bound hb m) N _⟩

#print axioms same_iff
#print axioms bijective
end Multiply.ExactTest
