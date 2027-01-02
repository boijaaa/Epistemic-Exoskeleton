import BinaryTables
import Period3
namespace Multiply.Binary

def word (X A Y B : W) (n : Nat) : W :=
  copies X n ++ (A ++ (copies Y n ++ B))

def loss (N : Mach) (w : W) := gap T N 0 0 w

def stage (M : Mach) (X A Y : W) (n : Nat) :=
  endAt M (endAt M (endAt M 0 (copies X n)) A) (copies Y n)

def gain (N : Mach) (X A Y : W) (n : Nat) :=
  gap T N (endAt T 0 (copies X n)) (endAt N 0 (copies X n)) (copies X 6) +
  gap T N (stage T X A Y n) (stage N X A Y n) (copies Y 6)

theorem stableStage (M : Mach) (X A Y : W) (n : Nat) (hn : 2 ≤ n) :
    stage M X A Y (n+6) = stage M X A Y n := by
  unfold stage
  rw [periodic3 M 0 X n hn,periodic3 M _ Y n hn]

theorem stableGain (N : Mach) (X A Y : W) (n : Nat) (hn : 2 ≤ n) :
    gain N X A Y (n+6) = gain N X A Y n := by
  unfold gain
  rw [periodic3 T 0 X n hn,periodic3 N 0 X n hn,stableStage T X A Y n hn,stableStage N X A Y n hn]

theorem growth (N : Mach) (X A Y B : W) (n : Nat) (hn : 2 ≤ n) :
    loss N (word X A Y B (n+6)) = loss N (word X A Y B n) + gain N X A Y n := by
  unfold loss word gain stage
  simp only [gap_append,periodic3 _ _ _ n hn]
  rw [copies_add X n 6,copies_add Y n 6,gap_append T N 0 0 (copies X n) (copies X 6),
    gap_append T N _ _ (copies Y n) (copies Y 6)]
  omega

def cert (N : Mach) (X A Y B : W) (k : Nat) : Bool :=
  (List.range 8).all (fun n =>
    decide (2*(k+2*n)+1 ≤ loss N (word X A Y B n)) &&
    (decide (n<2) || decide (24 ≤ gain N X A Y n)))

theorem certSound (N : Mach) (X A Y B : W) (k : Nat) (h : cert N X A Y B k = true)
    (n : Nat) : 2*(k+2*n)+1 ≤ loss N (word X A Y B n) ∧ (2 ≤ n → 24 ≤ gain N X A Y n) := by
  by_cases small : n < 8
  · have t := List.all_eq_true.mp h n (List.mem_range.mpr small)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
    exact ⟨t.1,fun u => t.2.resolve_left (by omega)⟩
  obtain ⟨m,hm,mn⟩ : ∃ m, 2 ≤ m ∧ n=m+6 := ⟨n-6,by omega,by omega⟩
  have prev := certSound N X A Y B k h m
  have g := prev.2 hm
  rw [mn,growth N X A Y B m hm,stableGain N X A Y m hm]
  constructor
  · have := prev.1;omega
  · exact fun _ => g
termination_by n
decreasing_by omega

theorem family (X A Y B : W) (k : Nat)
    (h : every (fun N => equivalent N || cert N X A Y B k) = true) (n : Nat) :
    robust T 0 (word X A Y B n) (k+2*n) := by
  intro y l a N d
  have q := sound _ h N
  simp only [Bool.or_eq_true] at q
  rcases q with e|g
  · exact correct N e
  have min := (certSound N X A Y B k g n).1
  have u := triangle (run N 0 (word X A Y B n)) (run T 0 (word X A Y B n)) y
    (by rw [len,l]) (by rw [len,l])
  unfold loss gap at min
  omega
#print axioms family
end Multiply.Binary
