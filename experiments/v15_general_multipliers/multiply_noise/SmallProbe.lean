import IsoCheck
import Encoding

namespace Multiply.ExactTest
variable {b m d : Nat}

/-- Value of a d-digit input taking the machine from carry zero to c.
    B = b^d ≥ m makes each interval [cB,(c+1)B) contain a multiple of m. -/
def accessNumber (d : Nat) (hm : 2 ≤ m) (big : m ≤ b^d) (c : Fin m) : Fin (b^d) :=
  ⟨(c.val*b^d+(m-1))/m, by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<m)).mpr
    have l := Nat.mul_le_mul_right (b^d) c.isLt
    change (c.val+1)*b^d ≤ m*b^d at l
    rw [Nat.succ_mul] at l
    rw [Nat.mul_comm (b^d)]
    omega⟩

def access (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (c : Fin m) :=
  if c.val = 0 then [] else digits b d hb (accessNumber d hm big c)

theorem access_hits (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (c : Fin m) :
    endAt (machine hb hm) ⟨0,by omega⟩ (access hb hm d big c) = c := by
  unfold access
  split
  · rename_i h; exact Fin.ext h.symm
  · let u := accessNumber d hm big c
    rw [(trueDigit hb hm (by omega : 2 ≤ b^d) _ u).2]
    apply Fin.ext
    change (m*((c.val*b^d+(m-1))/m)+0)/b^d = c.val
    have a := Nat.div_add_mod (c.val*b^d+(m-1)) m
    have v := Nat.mod_lt (c.val*b^d+(m-1)) (by omega : 0<m)
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul];omega)

/-- One test for every pair (carry, digit). All tests start in state zero.
    The x=0 tests already contain the signatures of all current states. -/
def probe (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (c : Fin m) (x : Fin b) :=
  access hb hm d big c ++ (x :: List.replicate d (⟨0,by omega⟩ : Fin b))

theorem probe_len (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (c : Fin m) (x : Fin b) :
    (probe hb hm d big c x).length ≤ 2*d+1 := by
  simp only [probe,List.length_append,List.length_cons,List.length_replicate,access]
  split <;> simp only [List.length_nil,digitsLength] <;> omega

private theorem stripInput (N M : Machine b m) (s t : Fin m) (u v : List (Fin b))
    (h : run N s (u++v) = run M t (u++v)) :
    run N (endAt N s u) v = run M (endAt M t u) v := by
  induction u generalizing s t with
  | nil => exact h
  | cons x u ih => exact ih _ _ (List.cons.inj h).2

private theorem shorten (N M : Machine b m) (s t : Fin m) (x : Fin b) (d : Nat)
    (h : run N s (x::List.replicate d x) = run M t (x::List.replicate d x)) :
    run N s (List.replicate d x) = run M t (List.replicate d x) := by
  induction d generalizing s t with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ] at h ⊢
    rw [run,run.eq_2 M] at h ⊢
    rw [(List.cons.inj h).1,ih _ _ (List.cons.inj h).2]

/-- A family of bm tests, independent of N, decides agreement on all possible inputs. -/
theorem probe_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (N : Machine b m) :
    (∀ c x, run N ⟨0,by omega⟩ (probe hb hm d big c x) =
      run (machine hb hm) ⟨0,by omega⟩ (probe hb hm d big c x)) ↔
    alike (machine hb hm) N ⟨0,by omega⟩ ⟨0,by omega⟩ := by
  refine ⟨?_,fun h _ _ => h _⟩
  intro h
  let M := machine hb hm
  let z : Fin m := ⟨0,by omega⟩
  let zero : Fin b := ⟨0,by omega⟩
  let Z := List.replicate d zero
  let g := fun c => endAt N z (access hb hm d big c)
  have gz : g z = z := by simp [g,z,access,endAt]
  have a (c x) : run N (g c) (x::Z) = run M c (x::Z) := by
    have q := stripInput N (machine hb hm) z z (access hb hm d big c) (x::Z) (h c x)
    unfold z at q
    rw [access_hits] at q
    exact q
  have sig (c) : run N (g c) Z = run M c Z := shorten N M _ _ zero d (a c zero)
  have bound : m ≤ b^Z.length := by simpa [Z] using big
  have inj (c e : Fin m) (eq : g c=g e) : c=e :=
    wideSeparate hb hm Z bound c e (by rw [←sig c,←sig e,eq])
  have step (c x) : N.step (g c) x = g (M.step c x) := by
    obtain ⟨e,he⟩ := full g inj (N.step (g c) x)
    have q : run N (N.step (g c) x) Z = run M (M.step c x) Z := (List.cons.inj (a c x)).2
    rw [←he,sig] at q
    rw [←he,wideSeparate hb hm Z bound e (M.step c x) q]
  have whole (c) : alike M N c (g c) := by
    intro u
    induction u generalizing c with
    | nil => rfl
    | cons x u ih =>
      have out : N.out (g c) x = M.out c x := (List.cons.inj (a c x)).1
      rw [run,run.eq_2 M,out,step,ih]
  have r := whole z
  rwa [gz] at r

theorem short_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (N : Machine b m) :
    (∀ w, w.length ≤ 2*d+1 → run N ⟨0,by omega⟩ w = run (machine hb hm) ⟨0,by omega⟩ w) ↔
    alike (machine hb hm) N ⟨0,by omega⟩ ⟨0,by omega⟩ :=
  ⟨fun h => (probe_iff hb hm d big N).mp (fun c x => h _ (probe_len hb hm d big c x)),
    fun h w _ => h w⟩

theorem distinguish (hb : 2 ≤ b) (hm : 2 ≤ m) (d : Nat) (big : m ≤ b^d) (N : Machine b m)
    (h : same hb hm N = false) :
    ∃ c x, run N ⟨0,by omega⟩ (probe hb hm d big c x) ≠
      run (machine hb hm) ⟨0,by omega⟩ (probe hb hm d big c x) := by
  apply Classical.byContradiction
  intro no
  have pass := (probe_iff hb hm d big N).mp (fun c x => Classical.byContradiction
    (fun ne => no ⟨c,x,ne⟩))
  have q := (same_iff hb hm N).mpr pass
  simp [h] at q
#print axioms probe_iff
#print axioms short_iff
#print axioms distinguish
end Multiply.ExactTest
