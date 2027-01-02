import Orbit
import Reachability
namespace Multiply
variable {α β : Type}
theorem coverLen [DecidableEq β] (xs ys : List β)
    (nd : xs.Nodup) (incl : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,n⟩ := List.nodup_cons.mp nd
    have mem := incl x (by simp)
    have l := ih (ys.erase x) n (fun y h =>
      (List.mem_erase_of_ne (show y≠x by intro e;subst y;contradiction)).mpr (incl _ (.tail _ h)))
    rw [List.length_erase_of_mem mem] at l
    have z := List.length_pos_of_mem mem
    rw [List.length_cons];omega

-- Allocate constrained rows first, then fill every remaining slot.
theorem allocate [DecidableEq β] (hard free : List α) (slots : List β)
    (ban : α → List β) (nd : slots.Nodup)
    (size : slots.length = hard.length + free.length)
    (room : ∀ x ∈ hard, (ban x).length ≤ free.length) :
    ∃ pairs : List (α × β), pairs.map Prod.fst = hard ++ free ∧
      (pairs.map Prod.snd).Perm slots ∧
      ∀ i ∈ (pairs.take hard.length), i.2 ∉ ban i.1 := by
  induction hard generalizing slots with
  | nil =>
    refine ⟨free.zip slots,?_,?_,by simp⟩
    · simp at size
      simp [List.map_fst_zip free slots (by omega)]
    · simp at size
      rw [List.map_snd_zip free slots (by omega)]
  | cons x xs ih =>
    have hl := room x (by simp)
    have pick : ∃ y ∈ slots, y ∉ ban x := by
      apply Classical.byContradiction
      intro no
      have q := coverLen slots (ban x) nd (fun y t => Classical.byContradiction fun e => no ⟨y,t,e⟩)
      rw [List.length_cons] at size; omega
    obtain ⟨y,m,d⟩ := pick
    obtain ⟨l,p,e,f⟩ := ih (slots.erase y) (nd.erase _)
      (by rw [List.length_erase_of_mem m];rw [List.length_cons] at size;omega)
      (fun i a => room i (.tail _ a))
    refine ⟨(x,y)::l,by simp [p],?_,?_⟩
    · exact (e.cons y).trans (List.perm_cons_erase m).symm
    · intro i h
      simp only [List.length_cons,List.take_succ_cons,List.mem_cons] at h
      rcases h with rfl|a
      · exact d
      · exact f i a

variable {b m : Nat}
theorem roomLarge (hb : 12 ≤ b) (hard free : List (Row b m)) (slots : List (Fin b))
    (ban : Row b m → List (Fin b)) (nd : slots.Nodup)
    (size : slots.length = hard.length+free.length)
    (many : b ≤ slots.length+3) (few : 2*hard.length ≤ b+1)
    (small : ∀ a ∈ hard, (ban a).length ≤ 3) :
    ∃ pairs : List (Row b m × Fin b), pairs.map Prod.fst = hard ++ free ∧
      (pairs.map Prod.snd).Perm slots ∧
      ∀ i ∈ (pairs.take hard.length), i.2 ∉ ban i.1 := by
  apply allocate _ _ _ _ nd size
  intro a h;have := small a h;omega
#print axioms roomLarge

theorem width (hb : 2 ≤ b) (hm : 2 ≤ m) (c : Fin m) (x y : Fin b)
    (a : (machine hb hm).step c x=c) (d : (machine hb hm).step c y=c) :
    y.val ≤ x.val + (b-1)/2 := by
  have u := congrArg Fin.val a
  have v := congrArg Fin.val d
  change (m*x.val+c.val)/b=c.val at u
  change (m*y.val+c.val)/b=c.val at v
  have s := Nat.div_add_mod (m*x.val+c.val) b
  have t := Nat.div_add_mod (m*y.val+c.val) b
  rw [u] at s;rw [v] at t
  have l := Nat.mod_lt (m*y.val+c.val) (by omega : 0<b)
  have q := Nat.mul_le_mul_right (y.val-x.val) hm
  rw [Nat.mul_sub_left_distrib m] at q
  omega
theorem fewLoops (hb : 2 ≤ b) (hm : 2 ≤ m) (c : Fin m) (xs : List (Fin b))
    (nd : xs.Nodup) (loops : ∀ x ∈ xs, (machine hb hm).step c x=c) :
    2*xs.length ≤ b+1 := by
  cases xs with
  | nil => simp
  | cons a l =>
    let xs := a::l
    have ex : ∃ n : Nat, ∃ x ∈ xs, x.val=n := ⟨a.val,a,by simp [xs]⟩
    obtain ⟨n,⟨x,mem,eq⟩,low⟩ := leastN _ ex
    let digit := fun i : Nat => (⟨(i+n)%b,Nat.mod_lt _ (by omega)⟩ : Fin b)
    let ys := (List.range ((b-1)/2+1)).map digit
    have z : xs.length ≤ ys.length := by
      refine coverLen xs ys nd ?_
      intro y h
      have e := width hb hm c x y (loops _ mem) (loops _ h)
      have t := low y.val ⟨y,h,rfl⟩
      refine List.mem_map.mpr ⟨y.val-n,List.mem_range.mpr (by omega),?_⟩
      apply Fin.ext
      change (y.val-n+n)%b=y.val
      rw [Nat.sub_add_cancel t,Nat.mod_eq_of_lt y.isLt]
    simp only [ys,xs,List.length_map,List.length_range] at z
    omega
#print axioms fewLoops
