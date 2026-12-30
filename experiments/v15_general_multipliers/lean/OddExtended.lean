import RigidLex

/-!
Odd bases 2k+1, with any number of rows. 0 is the central row.
The two sides s=0,1 alternate. Row 1+2d+s has offset d; offset 0
is the singleton row U. Directions are indexed by s, with A(i)
being 2i−1+s and B(i) being 2i−s. Three successive weight tests
first separate the sides, then fix the exceptional groups, and
finally fix all distance pairs.
-/
namespace Rigid.OddStrip

def side (s d : Nat) := 2*d+1+s
def a (s i : Nat) := 2*i-1+s
def b (s i : Nat) := 2*i-s
def mid (k s d : Nat) := b s (k-d+1) :: (List.range (d-2)).map (fun i => a s (i+2))

inductive Edge (k s : Nat) : Nat → List Nat → Prop
| u : Edge k s 0 [a s 1,a s 3]
| single {i : Nat} : 2 ≤ i → i ≠ 3 → Edge k s 0 [a s i]
| first : Edge k s 1 [a s 1]
| second : Edge k s 2 [a s 1,a s 2]
| third : Edge k s 3 [a s 3]
| triple : Edge k s 3 [a s 1,a s 2,b s k]
| head {d : Nat} : 4 ≤ d → Edge k s d [a s 1,a s d]
| middle {d : Nat} : 4 ≤ d → d ≤ k → Edge k s d (mid k s d)

def dist (r : Nat) : Int :=
  if r = 0 then 0 else if r%2 = 1 then ↑((r-1)/2) else -↑((r-1)/2)

inductive Cell (k : Nat) : Nat → List Nat → Prop
| pair {r i j : Nat} : 0 < i → 0 < j → i ≤ k → j ≤ k →
    ((i : Int) - j = dist r) → (r = 0 ∨ 3 ≤ r) →
    Cell k r [a 0 i, b 0 j]
| edge {s d : Nat} {g : List Nat} : s ≤ 1 → Edge k s d g → Cell k (side s d) g

theorem decomp {r : Nat} (h : r ≠ 0) :
    ∃ s d, s ≤ 1 ∧ r = side s d := by
  exact ⟨(r-1)%2, (r-1)/2,by omega,by unfold side; omega⟩

theorem sd {s d : Nat} (hs : s ≤ 1) :
    dist (side s d) = if s = 0 then ↑d else -↑d := by
  unfold dist side
  split <;> first | omega | (split <;> split <;> omega)

theorem dif {r t : Nat} (hr : r = 0 ∨ 3 ≤ r) (ht : t = 0 ∨ 3 ≤ t) (ne : r ≠ t) :
    dist r ≠ dist t := by
  unfold dist
  split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

def sign (r p : Nat) : Int :=
  if r = 0 then 0 else if r%2 = p%2 then -1 else 1

def delta (r p : Nat) : Int :=
  let v := dist r
  if p%2 = 1 then v*v - 2*v*(((p+1)/2:Nat):Int) else 2*v*((p/2:Nat):Int)

def c (m d : Nat) : Int :=
  if d = 0 then 0 else if d = 1 then 80*m else if d = 2 then 20*m
    else if d = 3 then 1 else 20*m-10*d

def top (m d i : Nat) : Int :=
  if i = 1 then
    if d = 0 then 120*m else if d = 1 then 80*m else if d = 2 then 100*m+4
      else if d = 3 then 200*m else 100*m+9*d
  else if d = 0 then (if i = 2 then 10 else if i = 3 then 2 else 0)
  else if d = 3 ∧ i = 2 then 20*(m:Int)*m
  else if 4 ≤ d ∧ i < d then c m d + d + 5
  else c m d

def rank (m r p : Nat) : Int :=
  let d := (r-1)/2
  if r = 0 then 0 else if r%2 = p%2 then top m d ((p+1)/2) else -c m d

theorem sa {s i : Nat} (hs : s ≤ 1) (hi : 0 < i) (r : Nat) :
    sign r (a s i) = if r = 0 then 0 else if r%2 = 1-s then -1 else 1 := by
  unfold sign
  rw [show a s i % 2 = 1-s by unfold a; omega]

theorem sb {s i : Nat} (hs : s ≤ 1) (hi : 0 < i) (r : Nat) :
    sign r (b s i) = -(if r = 0 then 0 else if r%2 = 1-s then (-1:Int) else 1) := by
  unfold sign b
  split <;> first | omega | (split <;> split <;> omega)

theorem ta {s i : Nat} (hs : s ≤ 1) (hi : 0 < i) (m d : Nat) :
    rank m (side s d) (a s i) = top m d i := by
  unfold rank
  simp only [show side s d ≠ 0 by unfold side; omega, if_false,
    show (side s d-1)/2=d by unfold side; omega,
    show side s d%2=a s i%2 by unfold side a; omega, if_true,
    show (a s i+1)/2 = i by unfold a; omega]

theorem tb {s i : Nat} (hs : s ≤ 1) (hi : 0 < i) (m d : Nat) :
    rank m (side s d) (b s i) = -c m d := by
  unfold rank
  simp only [show side s d ≠ 0 by unfold side; omega, if_false,
    show (side s d-1)/2=d by unfold side; omega,
    show side s d%2≠b s i%2 by unfold side b; omega]

theorem top_ge {i d m : Nat} (hd : d < m) (hm : 9 ≤ m) :
    c m d ≤ top m d i := by
  have high : 0 < 20*(m:Int)*m := Int.mul_pos (by omega) (by omega)
  by_cases hi : i = 1
  · simp [hi, top,c]
    split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))
  simp only [top,hi,if_false]
  split
  · rename_i h
    subst d
    simp [c]
    split <;> first | omega | (split <;> omega)
  split
  · rename_i h
    rw [h.1]
    simp [c]; omega
  split <;> omega

theorem top_eq {i d m : Nat} (hd : 0 < d) (hi : d < i) :
    top m d i = c m d := by
  simp [top,show i ≠ 1 by omega,show d ≠ 0 by omega,
    show ¬(d = 3 ∧ i = 2) by omega,show ¬i < d by omega]

theorem pair_beats {m r t i j : Nat}
    (hm : 9 ≤ m) (ht : t < m) (ipr : 0 < i) (jpr : 0 < j)
    (hr : r = 0 ∨ 3 ≤ r) (h : t = 0 ∨ 3 ≤ t) (ne : t ≠ r)
    (distEq : (i:Int)-j = dist r) :
    Beats sign (rank m) delta r t [a 0 i,b 0 j] := by
  have s (u : Nat) : isum (sign u) [a 0 i,b 0 j] = 0 := by
    simp only [isum,sa (by decide : 0 ≤ 1) ipr,sb (by decide : 0 ≤ 1) jpr]
    omega
  have e (u : Nat) : isum (delta u) [a 0 i,b 0 j] = dist u*dist u-2*dist u*dist r := by
    simp only [isum,delta,show (a 0 i)%2 = 1 by unfold a; omega,
      show (a 0 i+1)/2 = i by unfold a; omega,
      show (b 0 j)%2 ≠ 1 by unfold b; omega,show b 0 j / 2 = j by unfold b; omega,
      if_true,if_false]
    rw [←distEq,Int.mul_sub]; omega
  have rankPair (u : Nat) (_hu : u = 0 ∨ 3 ≤ u) :
      isum (rank m u) [a 0 i,b 0 j] =
      if u=0 then 0 else if u%2=1 then top m ((u-1)/2) i - c m ((u-1)/2)
        else top m ((u-1)/2) j - c m ((u-1)/2) := by
    simp only [isum,rank,show a 0 i%2=1 by unfold a; omega,
      show b 0 j%2=0 by unfold b; omega,show (a 0 i+1)/2=i by unfold a; omega,
      show (b 0 j+1)/2=j by unfold b; omega]
    split <;> first | omega | (split <;> split <;> omega)
  have zero : isum (rank m r) [a 0 i,b 0 j] = 0 := by
    rw [rankPair r hr]
    unfold dist at distEq
    split <;> first | omega | (split <;> rw [top_eq (by omega) (by omega)] <;> omega)
  have low : 0 ≤ isum (rank m t) [a 0 i,b 0 j] := by
    rw [rankPair t h]
    have a := top_ge (i:=i) (d:=(t-1)/2) (by omega) hm
    have b := top_ge (i:=j) (d:=(t-1)/2) (by omega) hm
    split <;> first | omega | (split <;> omega)
  unfold Beats
  rw [s,s,zero,e,e]
  have sq := square _ _ (dif h hr ne)
  omega

/-- Available positions on the opposite side of a given row. -/
def accepts (k d i : Nat) :=
  0 < d ∧ (i+d ≤ k ∨ (4 ≤ d ∧ i+d = k+1) ∨ (d = 3 ∧ i = k))

theorem onB {s d k i : Nat} {g : List Nat}
    (hs : s ≤ 1) (hi : 0 < i) (hk : 0 < k)
    (cell : Cell k (side s d) g) (mem : b s i ∈ g) :
    accepts k d i := by
  unfold accepts
  generalize he : side s d = r at cell
  cases cell with
  | @pair r u v up vp uk vk rd hr =>
    rw [←he,sd hs] at rd
    simp [b,a] at mem
    unfold side at he
    split at rd <;> omega
  | @edge t j g ht edge =>
    have st : s=t := by unfold side at he; omega
    have dj : d=j := by unfold side at he; omega
    subst t; subst j
    cases edge <;> simp [a,b,mid] at mem <;> first | omega | (obtain _|⟨_,_,_⟩ := mem <;> omega)

theorem noU {k t i j : Nat} {F : Shape} (hk : 0 < k) (ht : t < k+k+1)
    (hi : 0 < i) (hj : 0 < j)
    (free : ∀ q ∈ [a 0 i,b 0 j], Cell k t (F (2*k+1) t q) ∧ q ∈ F (2*k+1) t q) :
    t = 0 ∨ 3 ≤ t := by
  by_cases h : t = 0
  · exact Or.inl h
  right
  obtain ⟨s,d,hs,rfl⟩ := decomp h
  by_cases e : s = 0
  · subst s
    obtain ⟨c,m⟩ := free (b 0 j) (by simp)
    have := (onB (by decide : 0 ≤ 1) hj hk c m).1
    unfold side; omega
  · have h := show s=1 by omega
    subst s
    obtain ⟨c,m⟩ := free (a 0 i) (by simp)
    rw [show a 0 i = b 1 i by unfold a b; omega] at m
    have := (onB (by decide : 1 ≤ 1) hi hk c m).1
    unfold side; omega

theorem mid_sign (r s k d : Nat) (hs : s ≤ 1) (u : 4 ≤ d) (_v : d ≤ k) :
    isum (sign r) (mid k s d) =
      ((d:Int)-3)*(if r=0 then 0 else if r%2=1-s then -1 else 1) := by
  let z : Int := if r=0 then 0 else if r%2=1-s then -1 else 1
  have q (n : Nat) : isum (sign r) ((List.range n).map (fun i => a s (i+2))) = ↑n*z := by
    induction n with
    | zero => simp [isum]
    | succ n ih =>
      rw [List.range_succ,List.map_append,append,ih,List.map_cons,List.map_nil,
        isum,isum,sa hs (by omega),Int.ofNat_add,Int.add_mul]
      unfold z
      simp
  unfold mid
  rw [isum,sb hs (by omega),q,Int.ofNat_sub (by omega),Int.sub_mul,Int.sub_mul]
  unfold z
  omega

theorem edge_sign {k s d : Nat} {g : List Nat}
    (hs : s ≤ 1) (hk : 0 < k) (hg : Edge k s d g) (r : Nat) :
    ∃ z : Int, 0 < z ∧ isum (sign r) g =
      z*(if r=0 then 0 else if r%2=1-s then -1 else 1) := by
  cases hg with
  | middle h u => exact ⟨_,by omega,mid_sign _ _ _ _ hs h u⟩
  | u | second | head _ =>
    refine ⟨2,by decide,?_⟩
    rw [isum,isum,isum,sa hs (by omega),sa hs (by omega)]
    omega
  | first | third | single _ _ =>
    refine ⟨1,by decide,?_⟩
    rw [isum,isum,sa hs (by omega)]
    omega
  | triple =>
    refine ⟨1,by decide,?_⟩
    rw [isum,isum,isum,isum,sa hs (by omega),sa hs (by omega),sb hs hk]
    omega
end Rigid.OddStrip
