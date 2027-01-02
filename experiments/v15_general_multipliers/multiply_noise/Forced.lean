import FrontSharp
import WideReach
namespace Multiply.Force
variable {b m : Nat}

def swapAt (a t i : Fin m) : Fin m := if i=a then t else if i=t then a else i

private theorem involution (a t i : Fin m) : swapAt a t (swapAt a t i) = i := by
  unfold swapAt
  by_cases h : i=a
  · subst i
    by_cases h : t=a <;> simp [h]
  by_cases u : i=t
  · subst i; simp [h]
  simp [h,u]

def atCarry (M : Machine b m) (a t : Fin m) : Machine b m where
  out i x := M.out (swapAt a t i) x
  step i x := swapAt a t (M.step (swapAt a t i) x)

theorem start (M : Machine b m) (a t i : Fin m) (w : List (Fin b)) :
    run (atCarry M a t) i w = run M (swapAt a t i) w := by
  induction w generalizing i with
  | nil => rfl
  | cons x w ih => rw [run,run,ih]; simp [atCarry,involution]

theorem separated (hb : 2 ≤ b) (hm : 2 ≤ m) (k : Nat) (w : List (Fin b))
    (h : robust (machine hb hm) ⟨0,by omega⟩ w k) :
    frontSeparation hb hm (2*k+1) w := by
  let M := machine hb hm
  let a : Fin m := ⟨0,by omega⟩
  intro t ne
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨y,l,d,e⟩ := mid (run M t w) (run M a w) k (by simp [len]) (Nat.le_of_lt_succ small)
  have r : ∀ u, run (atCarry M a t) a u = run M t u :=
    fun u => by rw [start,show swapAt a t a=t by simp [swapAt]]
  have z := h y (l.trans (len M w t)) e (atCarry M a t) (by change distance (run _ a w) y ≤ k; rwa [r])
  let u := List.replicate m (⟨0,by omega⟩ : Fin b)
  have eq := z u
  change run (atCarry M a t) a u = run M a u at eq
  rw [r] at eq
  have et := wideSeparate hb hm u (by simpa [u] using Nat.le_of_lt (widePow hb m)) t a eq
  exact ne (congrArg Fin.val et)

/-- The true output begins with n copies of the maximal digit. -/
def maximal (M : Machine b m) (s : Fin m) : List (Fin b) → Nat → Prop
| _, 0 => True
| [], _+1 => False
| x::w, n+1 => (M.out s x).val = b-1 ∧ maximal M (M.step s x) w n

def powers (M : Machine b m) (s : Fin m) (w : List (Fin b)) (n D : Nat) :=
  ∀ i ≤ D, ∃ t : Fin m, t.val=s.val+b^i ∧ n+1 ≤ distance (run M t w) (run M s w)

private theorem mustWrap (hb : 2 ≤ b) (hm : 2 ≤ m) (s t : Fin m) (x : Fin b)
    (w : List (Fin b)) (next : t.val=s.val+1)
    (far : 2 ≤ distance (run (machine hb hm) t (x::w)) (run (machine hb hm) s (x::w))) :
    ((machine hb hm).out s x).val = b-1 ∧
    ((machine hb hm).step t x).val = ((machine hb hm).step s x).val+1 := by
  let M := machine hb hm
  have p := Nat.div_add_mod (m*x.val+s.val) b
  have q := Nat.div_add_mod (m*x.val+t.val) b
  have u := Nat.mod_lt (m*x.val+s.val) (by omega : 0 < b)
  have lt : M.step s x < M.step t x := by
    apply Nat.lt_of_le_of_ne
    · apply Nat.le_of_not_lt
      intro h
      have r := Nat.mul_le_mul_left b (show (m*x.val+t.val)/b + 1 ≤ (m*x.val+s.val)/b from h)
      rw [Nat.mul_succ] at r
      have := Nat.mod_lt (m*x.val+t.val) (by omega : 0 < b)
      omega
    · intro eq
      unfold M at eq
      rw [run,run.eq_2 _ s x,Fin.ext eq,distance,self] at far
      split at far <;> omega
  have g := Nat.mul_le_mul_left b (show (M.step s x).val+1 ≤ (M.step t x).val from lt)
  rw [Nat.mul_succ] at g
  obtain ⟨dec,_⟩ := stepShrink hb hm x s t (by omega)
  change (M.step t x).val - (M.step s x).val ≤ _ at dec
  constructor
  · change (m*x.val+s.val)%b=b-1
    change b*((m*x.val+s.val)/b)+b ≤ b*((m*x.val+t.val)/b) at g
    omega
  · change (M.step t x).val=(M.step s x).val+1
    omega

theorem needs (hb : 2 ≤ b) (hm : 2 ≤ m) (s : Fin m) (w : List (Fin b))
    (n D : Nat) (hn : 1 ≤ n) (h : powers (machine hb hm) s w n D) :
    maximal (machine hb hm) s w (n+D) := by
  let M := machine hb hm
  induction w generalizing s n D with
  | nil =>
    obtain ⟨_,_,f⟩ := h 0 (by omega)
    simp [run,distance] at f
  | cons x w ih =>
    obtain ⟨t,v,f⟩ := h 0 (by omega)
    rw [Nat.pow_zero] at v
    obtain ⟨mx,diag⟩ := mustWrap hb hm s t x w v (Nat.le_trans (by omega) f)
    cases D with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [Nat.add_zero,maximal]
        refine ⟨mx,?_⟩
        by_cases z : n=0
        · subst n;simp [maximal]
        refine ih _ n 0 (by omega) ?_
        intro i l
        have := Nat.eq_zero_of_le_zero l
        subst i
        refine ⟨M.step t x,by rw [Nat.pow_zero];exact diag,?_⟩
        rw [run,run.eq_2 _ s x,distance] at f
        unfold M
        split at f <;> omega
    | succ D =>
      rw [Nat.add_succ,maximal]
      refine ⟨mx,ih _ n D hn ?_⟩
      intro i l
      obtain ⟨r,eq,good⟩ := h (i+1) (by omega)
      have num : m*x.val+r.val=m*x.val+s.val+b*b^i := by
        rw [eq,Nat.pow_succ',Nat.add_assoc]
      have out : M.out r x=M.out s x := by
        apply Fin.ext
        change (m*x.val+r.val)%b=(m*x.val+s.val)%b
        rw [num,Nat.add_mul_mod_self_left]
      refine ⟨M.step r x,?_,?_⟩
      · change (m*x.val+r.val)/b=(m*x.val+s.val)/b+b^i
        rw [num,Nat.add_mul_div_left _ _ (by omega : 0<b)]
      · unfold M at out
        rw [run,run.eq_2 _ s x,distance,if_pos out,Nat.add_zero] at good
        exact good

theorem required (hb : 2 ≤ b) (hm : 2 ≤ m) (k D : Nat) (hk : 1 ≤ k)
    (lo : b^D < m) (w : List (Fin b))
    (h : robust (machine hb hm) ⟨0,by omega⟩ w k) :
    maximal (machine hb hm) ⟨0,by omega⟩ w (2*k+D) := by
  apply needs hb hm _ w (2*k) D (by omega)
  intro i hi
  have l := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : b>0) hi) lo
  exact ⟨⟨b^i,l⟩,by simp,separated hb hm k w h _ (Nat.ne_of_gt (Nat.pow_pos (by omega)))⟩
#print axioms required

/-- The final digit in the window need not be maximal. It still contributes
    against a unit carry. -/
private theorem bound (hb : 2 ≤ b) (hm : 2 ≤ m) (s t : Fin m)
    (w : List (Fin b)) (L d : Nat) (st : s < t)
    (hi : t.val - s.val < b^(d+1)) (len : L ≤ w.length)
    (h : maximal (machine hb hm) s w (L-1)) :
    L ≤ distance (run (machine hb hm) t w) (run (machine hb hm) s w) + d := by
  let M := machine hb hm
  induction L generalizing s t d w with
  | zero => omega
  | succ L ih =>
    cases w with
    | nil => simp at len
    | cons x w =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at len
      rw [Nat.add_sub_cancel] at h
      obtain ⟨dec,div⟩ := stepShrink hb hm x s t st
      have tail (pos : 0 < L) (d' : Nat)
          (lo : (M.step t x).val - (M.step s x).val < b^(d'+1)) :
          L ≤ distance (run (machine hb hm) ((machine hb hm).step t x) w)
            (run (machine hb hm) ((machine hb hm).step s x) w) + d' := by
        cases L with
        | zero => omega
        | succ l =>
          rw [maximal] at h
          exact ih _ _ _ d' (threshold hb hm x s h.1 t st) lo len h.2
      rw [run,run.eq_2 _ s x,distance]
      split
      · rename_i e
        have u := div e
        change b*((M.step t x).val - (M.step s x).val)=_ at u
        rw [Nat.pow_succ,Nat.mul_comm] at hi
        have g := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_of_eq u) hi)
        cases d with
        | zero =>
          rw [Nat.pow_zero] at g
          rw [show (M.step t x).val - (M.step s x).val=0 by omega,Nat.mul_zero] at u
          omega
        | succ d =>
          by_cases z : L=0
          · omega
          have := tail (by omega) d g
          omega
      · by_cases z : L=0
        · omega
        have := tail (by omega) d (Nat.lt_of_le_of_lt dec hi)
        omega

/-- Exactly which words separate all the rival starting carries. -/
theorem front_iff (hb : 2 ≤ b) (hm : 2 ≤ m) (n D : Nat) (hn : 1 ≤ n)
    (lo : b^D < m) (hi : m ≤ b^(D+1)) (w : List (Fin b)) :
    frontSeparation hb hm (n+1) w ↔ n+D+1 ≤ w.length ∧
    maximal (machine hb hm) ⟨0,by omega⟩ w (n+D) := by
  let z : Fin m := ⟨0,by omega⟩
  have hz : z.val=0 := rfl
  constructor
  · intro h
    constructor
    · let t : Fin m := ⟨b^D,lo⟩
      have ht : t.val=b^D := rfl
      have a := h t (by rw [ht]; exact Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have q := Nat.le_trans a (hiddenDigits hb hm z t D (by rw [hz,ht,Nat.zero_add]) w)
      omega
    apply needs hb hm _ w n D hn
    intro i l
    have small := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : b>0) l) lo
    exact ⟨⟨b^i,small⟩,by simp,h _ (Nat.ne_of_gt (Nat.pow_pos (by omega)))⟩
  · rintro ⟨l,h⟩ t ne
    have := bound hb hm z t w (n+D+1) D (by omega) (by omega) l h
    change n+1 ≤ distance _ (run _ z w)
    omega
#print axioms front_iff
end Multiply.Force
