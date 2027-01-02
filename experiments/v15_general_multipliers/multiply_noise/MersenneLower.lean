import LoopTail
import Mersenne
import Departure
namespace Multiply.LoopRivals
variable {m d : Nat}

private theorem oneTwo (hm : 2 ≤ m) (n : Nat) (w : W)
    (e : n=0 ∨ n=2) (p : pressure hm (z hm) (List.replicate n 0 ++ (1::w)))
    (a : cnt hm ((T hm).step (z hm) 1) w 0 = 3 - n)
    (b : cnt hm ((T hm).step (z hm) 1) w 1 = 0) : False := by
  let q : Fin m := ⟨1,by omega⟩
  have h := p q 0 rfl
  have f := tailOne hm q rfl w b (by omega)
  rcases e with rfl|rfl
  · change 3 ≤ distance (run (changeLoop hm q) (z hm) (1::w)) (run (T hm) (z hm) (1::w)) at h
    omega
  · have first : (changeLoop hm q).step (z hm) 0 = q := by simp [changeLoop]
    have next : (changeLoop hm q).step q 0 = z hm := by
      have ne : q ≠ z hm := by intro t;have := congrArg Fin.val t;cases this
      simp only [changeLoop,ne,false_and,if_false]
      apply Fin.ext
      change (m*0+1)/2=0
      simp
    have o : (changeLoop hm q).out (z hm) 0 = (T hm).out (z hm) 0 := rfl
    change 3 ≤ distance (run (changeLoop hm q) (z hm) (0::0::1::w))
      (run (T hm) (z hm) (0::0::1::w)) at h
    rw [run,run.eq_2 (T hm),first,zeroStep,distance,o,if_pos rfl,run,run.eq_2 (T hm),next,zeroStep,distance] at h
    split at h <;> omega

private theorem three (hm : 2 ≤ m) (big : 2 < m) (w : W)
    (p : pressure hm (z hm) (List.replicate 3 0 ++ (1::w)))
    (a : cnt hm ((T hm).step (z hm) 1) w 0 = 0)
    (b : cnt hm ((T hm).step (z hm) 1) w 1 = 0) : False := by
  let q : Fin m := ⟨2,big⟩
  let r : Fin m := ⟨1,by omega⟩
  have h := p q 1 rfl
  have f := tailTwo hm q (by change 2%2=0; decide) w b (by omega) (z hm)
  have first : (changeLoop hm q).step (z hm) 0 = q := by simp [changeLoop]
  have next : (changeLoop hm q).step q 0 = r := by
    have ne : q ≠ z hm := by intro t;have := congrArg Fin.val t;cases this
    simp only [changeLoop,ne,false_and,if_false]
    apply Fin.ext
    change (m*0+2)/2=1
    simp
  have last : (changeLoop hm q).step r 0 = z hm := by
    have ne : r ≠ z hm := by intro t;have := congrArg Fin.val t;cases this
    simp only [changeLoop,ne,false_and,if_false]
    apply Fin.ext
    change (m*0+1)/2=0
    simp
  have o : (changeLoop hm q).out (z hm) 0 = (T hm).out (z hm) 0 := rfl
  change 3 ≤ distance (run (changeLoop hm q) (z hm) (0::0::0::1::w))
    (run (T hm) (z hm) (0::0::0::1::w)) at h
  rw [run,run.eq_2 (T hm),first,zeroStep,distance,o,if_pos rfl,run,run.eq_2 (T hm),next,zeroStep,distance,
      run,run.eq_2 (T hm),last,zeroStep,distance,f,self] at h
  split at h <;> split at h <;> omega

private theorem one (hm : 2 ≤ m) (hd : 2 ≤ d) (eq : m+1=2^d) (w : W)
    (p : pressure hm (z hm) (List.replicate 1 0 ++ (1::w)))
    (a : cnt hm ((T hm).step (z hm) 1) w 0 = 2)
    (b : cnt hm ((T hm).step (z hm) 1) w 1 = 0) : False := by
  have prefixClaim : ∃ v, w=List.replicate (d-1) 0 ++ (1::v) := by
    apply Mersenne.onlyOut hm hd eq
    intro j l h
    have large : 2^j < m := by
      have u := Nat.pow_le_pow_right (by decide : 2>0) (show j+1 ≤ d by omega)
      have v := Nat.pow_le_pow_right (by decide : 2>0) l
      rw [Nat.pow_succ] at u
      rw [Nat.pow_one] at v
      omega
    let q : Fin m := ⟨2^j,large⟩
    have even : q.val%2=0 := by
      change 2^j%2=0
      rw [show j=(j-1)+1 by omega,Nat.pow_succ]
      omega
    have f := tailTwo hm q even w b (by omega) q
    have t := p q j rfl
    change 3 ≤ distance (run (changeLoop hm q) (z hm) (0::1::w))
      (run (T hm) (z hm) (0::1::w)) at t
    have o : (changeLoop hm q).out (z hm) 0 = (T hm).out (z hm) 0 := rfl
    have first : (changeLoop hm q).step (z hm) 0 = q := by simp [changeLoop]
    rw [run,run.eq_2 (T hm),first,zeroStep,distance,o,if_pos rfl,Nat.add_zero,f] at t
    exact ⟨q,rfl,t⟩
  obtain ⟨v,rfl⟩ := prefixClaim
  let u : W := 1 :: List.replicate (d-1) 0
  obtain ⟨ret,out,_⟩ := Mersenne.lap hm hd eq (z hm) rfl
  have e := add hm (z hm) u (1::v) 1
  have r : endAt (T hm) (z hm) u = z hm := ret
  have t : cnt hm (z hm) u 1 = 1 := out
  rw [r,t] at e
  change cnt hm (z hm) (1 :: (List.replicate (d-1) 0 ++ (1::v))) 1 = _ at e
  simp only [cnt,trace,List.count_cons_self] at e b
  omega

/-- For every binary multiplier 2^d - 1 with d ≥ 2 and one substitution,
    the row-frequency lower bound is strictly too small. -/
theorem strictMersenne (hm : 2 ≤ m) (hd : 2 ≤ d) (eq : m+1=2^d)
    (w : W) (h : robust (T hm) (z hm) w 1) : 6*m+1 ≤ w.length := by
  have low := wideLower (by decide : 2 ≤ 2) hm w 1 h
  apply Nat.le_of_not_lt; intro small
  have len : w.length = (2*1+1)*2*m := by omega
  have counts (x : Fin 2) : cnt hm (z hm) w x=3 :=
    wideTight (by decide : 2 ≤ 2) hm w 1 h len _ _
  have pr := start hm w h
  obtain ⟨v,rfl⟩ := Mersenne.first hm hd eq w h
  let u : W := 1 :: List.replicate (d-1) 0
  obtain ⟨ret,out,loop⟩ := Mersenne.lap hm hd eq (z hm) rfl
  have r : endAt (T hm) (z hm) u = z hm := ret
  have t : cnt hm (z hm) u 1 = 1 := out
  have f : cnt hm (z hm) u 0 = 0 := loop
  have p := drop hm (z hm) u (1::v) f pr
  rw [r] at p
  have p' := dropOne hm (z hm) 1 v (by simp) p
  have a : cnt hm (z hm) (u++(1::v)) 0=3 := counts 0
  have b : cnt hm (z hm) (u++(1::v)) 1=3 := counts 1
  rw [add,r,f] at a
  rw [add,r,t] at b
  simp only [cnt,trace,List.count_cons_of_ne (by simp : (z hm,(0 : Fin 2)) ≠ (z hm,1)),
    List.count_cons_self] at a b
  obtain ⟨n,y,ln,pp,aa,bb⟩ := decompose hm _ v p' (by unfold cnt;omega) (by unfold cnt;omega)
  have g : 2 < m := by
    have u := Nat.pow_le_pow_right (by decide : 2>0) hd
    change 4 ≤ 2^d at u
    omega
  have splits : (n=0 ∨ n=2) ∨ n=1 ∨ n=3 := by omega
  rcases splits with e|rfl|rfl
  · exact oneTwo hm n y e pp aa bb
  · exact one hm hd eq y pp aa bb
  · exact three hm g y pp aa bb
#print axioms strictMersenne

theorem no42 (w : W) (l : w.length=42) : ¬robust (machine (by decide : 2 ≤ 2) (by decide : 2 ≤ 7)) ⟨0,by decide⟩ w 1 := by
  intro h
  have := strictMersenne (by decide : 2 ≤ 7) (by decide : 2 ≤ 3) (by decide) w h
  omega
#print axioms no42
end Multiply.LoopRivals
