import Paths
import BlockUpper
import WideExistence
namespace Multiply.ExactTest
variable {b m : Nat}

/-- First exponent just below m. Fuel m is sufficient by widePow. -/
def depthTo (b m : Nat) : Nat → Nat
| 0 => 0
| n+1 => if b^(n+1)<m then n+1 else depthTo b m n

def depth (b m : Nat) := depthTo b m m

theorem depth_spec (hb : 2 ≤ b) (hm : 2 ≤ m) :
    b^(depth b m)<m ∧ m ≤ b^(depth b m+1) := by
  have aux (n : Nat) (enough : m ≤ b^(n+1)) :
      b^(depthTo b m n)<m ∧ m ≤ b^(depthTo b m n + 1) := by
    induction n with
    | zero => exact ⟨by simp [depthTo];omega,enough⟩
    | succ n ih =>
      rw [depthTo]
      split
      · exact ⟨by assumption,enough⟩
      · exact ih (by omega)
  exact aux m (Nat.le_trans (by omega : m ≤ m+1) (Nat.le_of_lt (widePow hb (m+1))))

theorem strictUpper (hb : 2 ≤ b) (hm : 2 ≤ m) (cop : Nat.gcd b m=1) :
    m < b^(depth b m+1) := by
  have hi := (depth_spec hb hm).2
  apply Nat.lt_of_le_of_ne hi
  intro e
  have h : b ∣ m := by rw [e,Nat.pow_succ']; exact Nat.dvd_mul_right _ _
  have := Nat.dvd_gcd (Nat.dvd_refl b) h
  rw [cop,Nat.dvd_one] at this
  omega

/-- Scan excess values in increasing order. The last value is known to fit. -/
def firstFit (test : Nat → Bool) : Nat → Nat → Nat
| 0, e => e
| n+1, e => if test e then e else firstFit test n (e+1)

theorem firstFit_spec (test : Nat → Bool) (n e : Nat) (hi : test (e+n)=true) :
    test (firstFit test n e)=true ∧
    ∀ a, e ≤ a → test a=true → firstFit test n e ≤ a := by
  induction n generalizing e with
  | zero =>
    rw [firstFit]
    exact ⟨hi,fun _ q _ => q⟩
  | succ n ih =>
    rw [firstFit]
    split
    · exact ⟨by assumption, fun _ q _ => q⟩
    · rename_i q
      obtain ⟨u,v⟩ := ih (e+1) (by rwa [show e+1+n=e+(n+1) by omega])
      refine ⟨u,fun a h y => v a ?_ y⟩
      have ne : a≠e := by intro r;subst a;contradiction
      omega

def ceiling (b m k : Nat) :=
  (2*k+1)*(b^(depth b m+1))*m*(depth b m+1)

def extra (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) :=
  firstFit (fits hb hm k (depth b m)) (ceiling b m k-base b m k) 0

def shortest (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) :=
  base b m k + extra hb hm k

theorem shortest_spec (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) :
    successful hb hm k (shortest hb hm k) ∧
    ∀ n, successful hb hm k n → shortest hb hm k ≤ n := by
  have f := fun e => fits_iff hb hm k (depth b m) e hk (depth_spec hb hm).1
  obtain ⟨⟨w,l,r⟩,low⟩ :=
    wideBounds hb hm hk cop (Nat.succ_pos _) (strictUpper hb hm cop)
  have u : base b m k ≤ ceiling b m k := by
    have q := low w r
    rw [l] at q
    exact q
  have h : fits hb hm k (depth b m) (0+(ceiling b m k-base b m k)) = true := by
    apply (f _).mpr
    rw [Nat.zero_add,Nat.add_sub_of_le u]
    exact ⟨w,l,r⟩
  obtain ⟨v,a⟩ := firstFit_spec _ _ _ h
  refine ⟨(f _).mp v,?_⟩
  rintro n ⟨t,p,g⟩
  have o : base b m k ≤ n := p ▸ low t g
  have ok := a (n-base b m k) (Nat.zero_le _) ((f _).mpr ⟨t,by rwa [Nat.add_sub_of_le o],g⟩)
  change extra hb hm k ≤ n-base b m k at ok
  unfold shortest
  omega

theorem monotone (hb : 2 ≤ b) (hm : 2 ≤ m) (k n l : Nat)
    (h : successful hb hm k n) (le : n ≤ l) : successful hb hm k l := by
  obtain ⟨w,p,r⟩ := h
  let v := List.replicate (l-n) (⟨0,by omega⟩ : Fin b)
  refine ⟨w++v,by simp [v,p];omega,?_⟩
  apply (ball _ _ _ _).mpr
  intro N a
  apply (ball _ _ _ _).mp r N
  rw [gap_append] at a
  omega

/-- Classification at every length, including non-coprime and multi-digit m. -/
theorem threshold (hb : 2 ≤ b) (hm : 2 ≤ m) (k n : Nat) (hk : 1 ≤ k) :
    successful hb hm k n ↔ Nat.gcd b m=1 ∧ shortest hb hm k ≤ n := by
  constructor
  · intro h
    have cop := (wideIff hb hm k hk).mp (by obtain ⟨w,_,a⟩ := h;exact ⟨w,a⟩)
    exact ⟨cop,(shortest_spec hb hm k hk cop).2 _ h⟩
  · rintro ⟨cop,h⟩
    exact monotone hb hm k _ _ (shortest_spec hb hm k hk cop).1 h

theorem exactMissing (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) :
    base b m k < shortest hb hm k ↔
      ∀ w, balanced hb hm k w →
        Force.maximal (machine hb hm) (initial hm) w (2*k+depth b m) →
        obstruction hb hm k w := by
  rw [←shortage hb hm k _ hk (depth_spec hb hm).1,threshold hb hm _ _ hk]
  simp [cop]

theorem extra_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (k e : Nat) (hk : 1 ≤ k)
    (cop : Nat.gcd b m=1) :
    extra hb hm k ≤ e ↔ fits hb hm k (depth b m) e=true := by
  rw [fits_iff hb hm _ _ _ hk (depth_spec hb hm).1,threshold hb hm _ _ hk]
  simp [cop,shortest]

/-- Total interface. none means that no finite example exists. -/
def answer (b m k : Nat) : Option Nat :=
  if hb : 2 ≤ b then
    if hm : 2 ≤ m then
      if 1 ≤ k ∧ Nat.gcd b m = 1 then some (shortest hb hm k) else none
    else none
  else none

theorem answer_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (k n : Nat) (hk : 1 ≤ k) :
    answer b m k = some n ↔
      successful hb hm k n ∧ ∀ j, successful hb hm k j → n ≤ j := by
  simp only [answer,dif_pos hb,dif_pos hm, hk,true_and]
  split
  · rename_i cop
    obtain ⟨u,v⟩ := shortest_spec hb hm k hk cop
    constructor
    · intro h; cases h;exact ⟨u,v⟩
    · rintro ⟨h,t⟩
      exact congrArg some (Nat.le_antisymm (v n h) (t _ u))
  · rename_i bad
    simp [threshold hb hm _ _ hk,bad]
#print axioms shortest_spec
#print axioms threshold
#print axioms exactMissing
#print axioms answer_iff
end Multiply.ExactTest
