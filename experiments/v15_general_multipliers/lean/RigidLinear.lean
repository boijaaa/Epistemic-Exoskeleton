import RigidRow

/-!
Weights on a strip with variable length. Each row of the matrix has
six left columns, six right columns, and two interior parity columns.
An affine ray moves a position by zero or two when the base grows by two.
Two independent directions suffice for an interior pair: the room on
its left and the room on its right can increase independently.
-/
namespace Rigid
open Multiplication (allBelow allBelow_iff)

abbrev Linear := Int × Int × Int
abbrev Matrix := Nat → Nat → Linear
abbrev Ray := Nat × Bool × Bool

def eval (w : Linear) (x y : Nat) := w.1 + w.2.1 * (x : Int) + w.2.2 * (y : Int)

def key (b p : Nat) : Nat :=
  if p ≤ 6 then p else if b-p ≤ 6 then 6+(b-p) else 13 + p%2

def wt (M : Matrix) (B b r p : Nat) : Int :=
  eval (M r (key b p)) ((b-B)/2) (p/2)

def shift (x y : Nat) (q : Ray) : Nat :=
  q.1 + (if q.2.1 then 2*x else 0) + (if q.2.2 then 2*y else 0)

def stable (b : Nat) (q : Ray) : Bool :=
  decide (0 < q.1 ∧ q.1 < b) &&
   (if q.1 ≤ 6 then !q.2.1 && !q.2.2 else if b-q.1 ≤ 6 then q.2.1 && q.2.2 else true)

theorem key_shift {q : Ray} {b : Nat} (h : stable b q = true) (x y : Nat) :
    key (b+2*x+2*y) (shift x y q) = key b q.1 := by
  obtain ⟨p,u,v⟩ := q
  cases u <;> cases v <;> simp [stable] at h <;> simp [shift,key]
  all_goals split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))

def part (M : Matrix) (B b r : Nat) (q : Ray) : Linear :=
  let w := M r (key b q.1)
  (eval w ((b-B)/2) (q.1/2), w.2.1 + (if q.2.1 then w.2.2 else 0),
    w.2.1 + (if q.2.2 then w.2.2 else 0))

theorem part_eval {M : Matrix} {B b : Nat} (hB : B ≤ b) {q : Ray}
    (h : stable b q = true) (r x y : Nat) :
    wt M B (b+2*x+2*y) r (shift x y q) = eval (part M B b r q) x y := by
  unfold wt
  rw [key_shift h]
  have step : (b+2*x+2*y-B)/2 = (b-B)/2 + x + y := by omega
  rw [step]
  obtain ⟨p,u,v⟩ := q
  cases u <;> cases v <;>
    simp only [part,eval,shift,Bool.false_eq_true,if_false,if_true,Nat.add_zero] <;>
    simp only [show (p+2*x+2*y)/2 = p/2+x+y by omega,
      show (p+2*x)/2 = p/2+x by omega,show (p+2*y)/2 = p/2+y by omega,
      Int.ofNat_add,Int.mul_add,Int.add_mul,Int.zero_mul] <;> omega

def cost (M : Matrix) (B b r : Nat) : List Ray → Linear
  | [] => (0,0,0)
  | q::qs =>
    let t := part M B b r q
    let s := cost M B b r qs
    (t.1+s.1,t.2.1+s.2.1,t.2.2+s.2.2)

theorem cost_eval {M : Matrix} {B b : Nat} (hB : B ≤ b) {qs : List Ray}
    (h : qs.all (stable b) = true) (r x y : Nat) :
    isum (wt M B (b+2*x+2*y) r) (qs.map (shift x y)) = eval (cost M B b r qs) x y := by
  induction qs with
  | nil => simp [isum, cost,eval]
  | cons q qs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,isum,part_eval hB h.1,ih h.2]
    simp only [cost, eval, Int.add_mul]
    omega

def less (a d : Linear) : Bool :=
  decide (a.1 < d.1 ∧ a.2.1 ≤ d.2.1 ∧ a.2.2 ≤ d.2.2)

theorem less_eval {a d : Linear} (h : less a d = true) (x y : Nat) :
    eval a x y < eval d x y := by
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true h
  have := Int.mul_le_mul_of_nonneg_right h₂ (Int.ofNat_nonneg x)
  have := Int.mul_le_mul_of_nonneg_right h₃ (Int.ofNat_nonneg y)
  unfold eval
  omega

def checkRay (M : Matrix) (B b m r : Nat) (qs : List Ray) : Bool :=
  decide (B ≤ b) && qs.all (stable b) &&
  allBelow m (fun t => t == r || less (cost M B b r qs) (cost M B b t qs))

theorem ray {M : Matrix} {B b m r : Nat} {qs : List Ray} (h : checkRay M B b m r qs = true)
    (x y : Nat) :
    Cheapest (wt M B (b+2*x+2*y)) m r (qs.map (shift x y)) := by
  simp only [checkRay,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lo,ok⟩,less⟩ := h
  intro t ht ne
  rw [cost_eval lo ok,cost_eval lo ok]
  exact less_eval (by simpa [ne] using allBelow_iff.mp less t ht) x y

def checkOne (M : Matrix) (B b m r : Nat) (g : List Nat) : Bool :=
  allBelow m (fun t => t == r || decide (isum (wt M B b r) g < isum (wt M B b t) g))

theorem one {M : Matrix} {B b m r : Nat} {g : List Nat} (h : checkOne M B b m r g = true) :
    Cheapest (wt M B b) m r g := by
  intro t ht ne
  exact of_decide_eq_true (by simpa [ne] using allBelow_iff.mp h t ht)

end Rigid
