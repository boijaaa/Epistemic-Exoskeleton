import Forced
import WideLower

namespace Multiply.Mersenne
open Force
variable {m : Nat}
abbrev W := List (Fin 2)
abbrev T (hm : 2 ≤ m) := machine (by decide : 2 ≤ 2) hm

private theorem odd (d : Nat) : 2^(d+1)-1=2*(2^d-1)+1 := by
  have := Nat.pow_pos (by decide : 0 < 2) (n := d)
  rw [Nat.pow_succ]
  omega

theorem launch (hm : 2 ≤ m) (a : Fin m) (ha : a.val=0) (d : Nat)
    (hd : m=2^(d+1)-1) (w : W) (n : Nat) (h : maximal (T hm) a w (n+1)) :
    ∃ v : W, w=1::v ∧ maximal (T hm) ((T hm).step a 1) v n ∧
      ((T hm).step a 1).val=2^d-1 := by
  cases w with
  | nil => simp [maximal] at h
  | cons x w =>
    rw [maximal] at h
    have eq : x=1 := by
      have e := h.1
      change (m*x.val+a.val)%2=1 at e
      by_cases z : x.val=0
      · simp [z,ha] at e
      omega
    subst x
    refine ⟨w,rfl,h.2,?_⟩
    change (m*1+a.val)/2=2^d-1
    rw [ha,hd,odd]
    omega

private theorem descend (hm : 2 ≤ m) (hm' : m%2=1) (a s : Fin m) (ha : a.val=0)
    (d : Nat) (hs : s.val=2^d-1) (w : W) (n : Nat) (h : maximal (T hm) s w (d+n)) :
    ∃ v : W, w=List.replicate d 0 ++ v ∧ maximal (T hm) a v n ∧
      endAt (T hm) s (List.replicate d 0) = a ∧
      ∀ x : Fin 2, (trace (T hm) s (List.replicate d 0)).count (a,x) = 0 := by
  induction d generalizing s w with
  | zero =>
    simp only [Nat.pow_zero] at hs
    have e : s=a := by omega
    subst s
    exact ⟨w,rfl,by simpa using h,rfl,fun x => rfl⟩
  | succ d ih =>
    cases w with
    | nil => rw [Nat.succ_add,maximal] at h; contradiction
    | cons x w =>
      rw [Nat.succ_add,maximal] at h
      rw [odd] at hs
      have e := h.1
      change (m*x.val+s.val)%2=1 at e
      have eq : x=0 := by
        by_cases z : x.val=1
        · rw [z,Nat.mul_one] at e
          omega
        omega
      subst x
      have next : ((T hm).step s 0).val=2^d-1 := by
        change (m*0+s.val)/2=2^d-1
        omega
      obtain ⟨v,l,g,f,c⟩ := ih _ next _ h.2
      refine ⟨v,by rw [List.replicate_succ,List.cons_append,l],g,?_,?_⟩
      · rw [List.replicate_succ,endAt];exact f
      · intro y
        have ne : (a,y) ≠ (s,0) := by intro same;have := congrArg Prod.fst same; simp at this;omega
        rw [List.replicate_succ,trace,List.count_cons_of_ne ne]
        exact c y

theorem onlyOut {d m : Nat} (hm : 2 ≤ m) (hd : 2 ≤ d) (eq : m+1=2^d)
    (w : List (Fin 2))
    (h : ∀ j : Nat, 1 ≤ j → j < d → ∃ t : Fin m, t.val = 2^j ∧
      3 ≤ distance (run (machine (by decide : 2 ≤ 2) hm) t (1::w))
        (run (machine (by decide : 2 ≤ 2) hm) ⟨0,by omega⟩ (1::w))) :
    ∃ u, w = List.replicate (d-1) 0 ++ (1::u) := by
  let a : Fin m := ⟨0,by omega⟩
  have ha : a.val=0 := rfl
  let M := T hm
  have hm' : m=2^((d-1)+1)-1 := by
    rw [show d-1+1=d by omega];omega
  have p : powers M (M.step a 1) w 2 (d-2) := by
    intro i l
    obtain ⟨r,hr,g⟩ := h (i+1) (by omega) (by omega)
    have num : m*1+r.val=m*1+a.val+2*2^i := by
      rw [hr,Nat.pow_succ',ha,Nat.add_zero]
    have out : M.out r 1=M.out a 1 := by
      apply Fin.ext
      change (m*1+r.val)%2=(m*1+a.val)%2
      rw [num,Nat.add_mul_mod_self_left]
    refine ⟨M.step r 1,?_,?_⟩
    · change (m*1+r.val)/2=(m*1+a.val)/2+2^i
      rw [num,Nat.add_mul_div_left _ _ (by decide : 0<2)]
    · change 3 ≤ distance (run M r (1::w)) (run M a (1::w)) at g
      rw [run,run.eq_2 _ a 1,distance,if_pos out,Nat.add_zero] at g
      exact g
  have f := needs (by decide : 2 ≤ 2) hm (M.step a 1) w 2 (d-2) (by omega) p
  rw [show 2+(d-2)=(d-1)+1 by omega] at f
  have ss : (M.step a 1).val=2^(d-1)-1 := by
    change (m*1+a.val)/2=2^(d-1)-1
    rw [ha,hm',odd];omega
  have md : m%2=1 := by rw [hm',odd]; omega
  obtain ⟨q,rfl,s,_,_⟩ := descend hm md a _ ha (d-1) ss w 1 f
  obtain ⟨u,rfl,_,_⟩ := launch hm a ha (d-1) hm' q 0 s
  exact ⟨u,rfl⟩

theorem first {d m : Nat} (hm : 2 ≤ m) (hd : 2 ≤ d) (eq : m+1=2^d)
    (w : List (Fin 2)) (h : robust (machine (by decide : 2 ≤ 2) hm) ⟨0,by omega⟩ w 1) :
    ∃ u, w = 1 :: (List.replicate (d-1) 0 ++ (1::u)) := by
  have ha : m=2^((d-1)+1)-1 := by rw [show d-1+1=d by omega];omega
  have p := required (by decide : 2 ≤ 2) hm 1 0 (by decide) (by simp;omega) w h
  obtain ⟨v,rfl,_,_⟩ := launch hm _ rfl (d-1) ha w 1 p
  suffices ∃ u, v = List.replicate (d-1) 0 ++ (1::u) by
    obtain ⟨u,rfl⟩ := this
    exact ⟨u,rfl⟩
  apply onlyOut hm hd eq v
  intro i _ l
  have hi := Nat.pow_le_pow_right (by decide : 2>0) (show i ≤ d-1 by omega)
  have hv := Nat.pow_le_pow_right (by decide : 2>0) (show 1 ≤ d-1 by omega)
  rw [show d=(d-1)+1 by omega, Nat.pow_succ] at eq
  rw [Nat.pow_one] at hv
  exact ⟨⟨2^i,by omega⟩,rfl,separated (by decide : 2 ≤ 2) hm 1 _ h _
    (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2)))⟩
#print axioms first
#print axioms onlyOut

private theorem zeros (hm : 2 ≤ m) (a s : Fin m) (ha : a.val=0) (d : Nat)
    (hs : s.val=2^d-1) :
    endAt (T hm) s (List.replicate d 0) = a ∧
    ∀ x : Fin 2, (trace (T hm) s (List.replicate d 0)).count (a,x) = 0 := by
  induction d generalizing s with
  | zero =>
    simp only [Nat.pow_zero] at hs
    have e : s=a := by omega
    subst s
    exact ⟨rfl,fun x => rfl⟩
  | succ d ih =>
    rw [odd] at hs
    have next : ((T hm).step s 0).val=2^d-1 := by
      change (m*0+s.val)/2=2^d-1
      omega
    obtain ⟨f,c⟩ := ih _ next
    constructor
    · rw [List.replicate_succ,endAt];exact f
    · intro y
      have ne : (a,y) ≠ (s,0) := by intro same;have := congrArg Prod.fst same; simp at this;omega
      rw [List.replicate_succ,trace,List.count_cons_of_ne ne]
      exact c y

theorem lap {d m : Nat} (hm : 2 ≤ m) (hd : 2 ≤ d) (eq : m+1=2^d)
    (a : Fin m) (ha : a.val=0) :
    let M := machine (by decide : 2 ≤ 2) hm
    let p : List (Fin 2) := 1::List.replicate (d-1) 0
    endAt M a p = a ∧ (trace M a p).count (a,1) = 1 ∧ (trace M a p).count (a,0) = 0 := by
  have hm' : m=2^((d-1)+1)-1 := by rw [show d-1+1=d by omega];omega
  have ss : ((T hm).step a 1).val=2^(d-1)-1 := by
    change (m*1+a.val)/2=2^(d-1)-1
    rw [ha,hm',odd];omega
  obtain ⟨f,c⟩ := zeros hm a _ ha (d-1) ss
  dsimp only
  rw [endAt,trace,List.count_cons_self,List.count_cons_of_ne (by simp : (a,(0:Fin 2)) ≠ (a,1))]
  exact ⟨f,by rw [c],c _⟩
#print axioms lap
end Multiply.Mersenne
