import OddExtended
namespace Rigid.OddStrip

def bump (m t : Nat) : Int :=
  if t = 3 then 20*(m:Int)*m-1 else if 4 ≤ t then ((t:Int)-2)*(t+5) else 0

theorem total_top {m s n t : Nat} (hs : s ≤ 1) (ht : 0 < t) :
    isum (rank m (side s t)) ((List.range n).map (fun i => a s (i+2))) =
    (n:Int)*c m t +
      (if t = 3 then (if n = 0 then 0 else 20*(m:Int)*m-1)
        else if 4 ≤ t then ↑(min n (t-2))*(t+5) else 0) := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [List.range_succ,List.map_append,append,ih,List.map_cons,List.map_nil,
      isum,isum,ta hs (by omega),Int.ofNat_add,Int.add_mul]
    have top_eq : top m t (n+2) = if t=3 ∧ n=0 then 20*(m:Int)*m else
        if 4 ≤ t ∧ n+2 < t then c m t + t + 5 else c m t := by
      simp [top,show t ≠ 0 by omega]
    rw [top_eq]
    by_cases h : t = 3
    · subst t
      by_cases nh : n = 0 <;> simp [c,nh] <;> omega
    simp only [h,false_and,if_false]
    by_cases ht4 : 4 ≤ t
    · simp only [ht4,true_and,if_true]
      by_cases u : n+2 < t
      · rw [if_pos u,show min n (t-2) = n by omega,
          show min (n+1) (t-2) = n+1 by omega,Int.ofNat_add,Int.add_mul]
        simp; omega
      · rw [if_neg u,show min n (t-2) = t-2 by omega,
          show min (n+1) (t-2) = t-2 by omega]
        simp; omega
    · simp [ht4]

theorem total_mid {m s d t k : Nat} (hs : s ≤ 1) (ht : 0 < t) (td : t ≤ d) (hd : 4 ≤ d)
    (_dk : d ≤ k) :
    isum (rank m (side s t)) (mid k s d) = ((d:Int)-3)*c m t + bump m t := by
  unfold mid
  rw [isum,tb hs (by omega),total_top hs ht]
  rw [show min (d-2) (t-2) = t-2 by omega,Int.ofNat_sub (by omega),
    Int.sub_mul,Int.sub_mul]
  simp only [bump,show d-2≠0 by omega,if_false]
  by_cases e : 4 ≤ t
  · rw [Int.ofNat_sub (by omega),show ((2:Nat):Int) = 2 by rfl]; omega
  · simp only [e, if_false]; omega

theorem bump_small {m d : Nat} (hd : 4 ≤ d) :
    bump m d < ((d:Int)-3)*(10*d) := by
  simp only [bump,show d≠3 by omega,hd,if_false,if_true]
  let x : Int := d
  change (x-2)*(x+5) < (x-3)*(10*x)
  have h := Int.mul_nonneg (show 0 ≤ x - 4 by unfold x; omega) (show 0 ≤ x by unfold x; omega)
  rw [Int.sub_mul] at h
  rw [Int.sub_mul, Int.mul_add, Int.sub_mul, ←Int.mul_assoc, Int.mul_comm x 10,Int.mul_assoc]
  unfold x at *
  omega

theorem lower_mid {m d : Nat} (hd : 4 ≤ d) :
    ((d:Int)-3)*c m d + bump m d < ((d:Int)-3)*(20*m) := by
  have h := bump_small (m:=m) hd
  rw [show c m d = 20*m-10*(d:Int) by
    simp [c, show d≠0 by omega,show d≠1 by omega,show d≠2 by omega,show d≠3 by omega]]
  rw [Int.mul_sub]
  omega

theorem win_mid {m d t : Nat} (hd : 4 ≤ d) (dm : d < m) (ht : 0 < t) (td : t < d) :
    ((d:Int)-3)*c m d + bump m d < ((d:Int)-3)*c m t + bump m t := by
  have low := lower_mid (m:=m) hd
  have mo := Int.mul_le_mul_of_nonneg_left (show 20*(m:Int) ≤ 80*m by omega)
    (show 0 ≤ (d:Int)-3 by omega)
  have big := Int.mul_lt_mul_of_pos_right (show (d:Int)-3 < m by omega)
    (show 0 < 20*(m:Int) by omega)
  rw [Int.mul_comm (m:Int) (20*m)] at big
  by_cases h : t ≤ 3
  · have h' : t=1 ∨ t=2 ∨ t=3 := by omega
    rcases h' with rfl|rfl|rfl <;> simp [c,bump] at * <;> omega
  have caseD : c m d = 20*m-10*(d:Int) := by
    simp [c, show d≠0 by omega,show d≠1 by omega,show d≠2 by omega,show d≠3 by omega]
  have caseT : c m t = 20*m-10*(t:Int) := by
    simp [c, show t≠0 by omega,show t≠1 by omega,show t≠2 by omega,show t≠3 by omega]
  rw [caseD,caseT]
  simp only [bump,hd,show 4 ≤ t by omega,show d ≠ 3 by omega,show t ≠ 3 by omega,if_true,if_false]
  let x : Int := d
  let y : Int := t
  have n := Int.mul_pos (show 0 < x-y by unfold x y; omega)
    (show 0 < 9*x-y-33 by unfold x y; omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, ←Int.mul_assoc x 9,
    ←Int.mul_assoc y 9, Int.mul_comm x 9, Int.mul_comm y 9, Int.mul_assoc 9,
    Int.mul_assoc 9, Int.mul_comm y x] at n
  change (x-3)*(20*m-10*x)+(x-2)*(x+5)<(x-3)*(20*m-10*y)+(y-2)*(y+5)
  rw [Int.mul_sub,Int.mul_sub (x-3) (20*m) (10*y),Int.sub_mul,
    Int.sub_mul,Int.sub_mul,Int.sub_mul,Int.sub_mul (y: Int) 2, Int.mul_add x x 5,Int.mul_add y y 5,← Int.mul_assoc x 10,
    Int.mul_comm x 10,Int.mul_assoc 10,←Int.mul_assoc x 10,Int.mul_comm x 10,Int.mul_assoc 10 (x) y]
  omega

theorem edge_rank {k m s d t : Nat} {g : List Nat}
    (hm : 9 ≤ m) (hs : s ≤ 1) (hd : d < m) (ht : t < m)
    (ne : t ≠ d) (hg : Edge k s d g)
    (feasible : ∀ i, 0 < i → b s i ∈ g → accepts k t i)
    (hk : 0 < k) :
    isum (rank m (side s d)) g < isum (rank m (side s t)) g := by
  have high : 9*(20*(m:Int)) ≤ 20*(m:Int)*m := by
    rw [Int.mul_comm 9 (20*m)]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
  cases hg with
  | triple =>
    have h := feasible k hk (by simp)
    unfold accepts at h
    omega
  | @middle d h dk =>
    have h' := feasible (k-d+1) (by omega) (by simp [mid])
    unfold accepts at h'
    have lt : t < d := by omega
    rw [total_mid hs (by omega) (by omega) h dk,total_mid hs (by omega) (by omega) h dk]
    exact win_mid h hd (by omega) lt
  | u =>
    rw [isum,isum,isum,isum,isum,isum,ta hs (by decide),ta hs (by decide),ta hs (by decide),ta hs (by decide)]
    rcases ht' with rfl|rfl|rfl|rfl|h
    all_goals simp [top,c] <;> first | omega | (simp [show t≠0 by omega,show t≠1 by omega,
      show t≠2 by omega,show t≠3 by omega,show 4≤t by omega,show 3<t by omega] <;> omega)
  | @single i lo hi =>
    rw [isum,isum,isum,isum,ta hs (by omega),ta hs (by omega)]
    rcases ht' with rfl|rfl|rfl|rfl|h
    all_goals simp [top,c,show i ≠ 1 by omega,hi] <;> first | omega | (split <;> omega) |
      (simp [show t≠0 by omega,show t≠1 by omega,show t≠2 by omega,show t≠3 by omega,
        show 4≤t by omega] <;> split <;> first | omega | (split <;> omega))
  | first =>
    rw [isum,isum,isum,isum,ta hs (by decide),ta hs (by decide)]
    rcases ht' with rfl|rfl|rfl|rfl|h
    all_goals simp [top,c] <;> first | omega | (simp [show t≠0 by omega,show t≠1 by omega,
      show t≠2 by omega,show t≠3 by omega] <;> omega)
  | second =>
    rw [isum,isum,isum,isum,isum,isum,ta hs (by decide),ta hs (by decide),ta hs (by decide),ta hs (by decide)]
    rcases ht' with rfl|rfl|rfl|rfl|h
    all_goals simp [top,c] <;> first | omega | (simp [show t≠0 by omega,show t≠1 by omega,
      show t≠2 by omega,show t≠3 by omega,show 4≤t by omega,show 2<t by omega] <;> omega)
  | third =>
    rw [isum,isum,isum,isum,ta hs (by decide),ta hs (by decide)]
    rcases ht' with rfl|rfl|rfl|rfl|h
    all_goals simp [top,c] <;> first | omega | (simp [show t≠0 by omega,show t≠1 by omega,
      show t≠2 by omega,show t≠3 by omega,show 4≤t by omega,show 3<t by omega] <;> omega)
  | @head d hh =>
    rw [isum,isum,isum,isum,isum,isum,ta hs (by omega),ta hs (by omega),ta hs (by omega),ta hs (by omega)]
    rcases ht' with rfl|rfl|rfl|rfl|h
    all_goals simp [top,c,show d≠0 by omega,show d≠1 by omega,show d≠2 by omega,show d≠3 by omega] <;>
      first | omega | (simp [show t≠0 by omega,show t≠1 by omega,
      show t≠2 by omega,show t≠3 by omega,show 4≤t by omega] <;> split <;> omega)

end Rigid.OddStrip
