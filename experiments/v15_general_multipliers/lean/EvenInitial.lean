import EvenFree
namespace Rigid.EvenStrip
open Kind Wide
set_option maxHeartbeats 1000000

theorem rearrange {k : Kind} {x y u v : Int} (h : Margin k x y)
    (e : x = u) (f : y = v) : Margin k u v := e ▸ f ▸ h

theorem small0 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (_tlo : t < b) (ne : t ≠ 0)
    (ng : ev b 0 p ≠ []) (free : ∀ q ∈ ev b 0 p, ev b t q ≠ []) :
    Pref b m 0 t (ev b 0 p) := by
  have defn : ev b 0 = row b 1 5 0 [[b-3],[b-5,b-1]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : i%2=1 := by omega
    have iq : (i+5)%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).1
    · simp [rate,ip,iq,show family 0 = pos by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_a2 hm _ (family_ok ht)
    rw [show [b-3] = [A b 2] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=2) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 0 = pos by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_p hm _ (family_ok ht)
    rw [show [b-5,b-1] = [A b 3,A b 1] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=3) par (by omega),wa_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 0 = pos by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega

theorem small1 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (_tlo : t < b) (ne : t ≠ 1)
    (ng : ev b 1 p ≠ []) (free : ∀ q ∈ ev b 1 p, ev b t q ≠ []) :
    Pref b m 1 t (ev b 1 p) := by
  have defn : ev b 1 = row b 1 3 0 [[b-3,b-1]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : i%2=1 := by omega
    have iq : (i+3)%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).1
    · simp [rate,ip,iq,show family 1 = pos by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_q hm _ (family_ok ht)
    rw [show [b-3,b-1] = [A b 2,A b 1] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=2) par (by omega),wa_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 1 = pos by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega

theorem small2 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (tlo : t < b) (ne : t ≠ 2)
    (ng : ev b 2 p ≠ []) (free : ∀ q ∈ ev b 2 p, ev b t q ≠ []) :
    Pref b m 2 t (ev b 2 p) := by
  have defn : ev b 2 = row b 2 5 1 [[b-6],[b-4],[1,b-2,b-1]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : (i+5)%2=1 := by omega
    have iq : i%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).2
    · simp [rate,ip,iq,show family 2 = neg by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_b2 hm _ (family_ok ht) (i:=3) (by decide)
    rw [show [b-6] = [B b 3] by simp [A,B] <;> omega]
    simp only [isum,wb_ok (i:=3) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 2 = neg by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_b2 hm _ (family_ok ht) (i:=2) (by decide)
    rw [show [b-4] = [B b 2] by simp [A,B] <;> omega]
    simp only [isum,wb_ok (i:=2) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 2 = neg by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_u hm _ (family_ok ht) (i:=b/2) (by omega) (no_U hb par tlo (free 1 (by simp)) (free (b-1) (by simp)) (free (b-2) (by simp)))
    rw [show [1,b-2,b-1] = [A b (b/2),B b 1,A b 1] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=(b/2)) par (by omega),wb_ok (i:=1) par (by omega),wa_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 2 = neg by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega

theorem small3 {b m t p : Nat} (hm : 10 ≤ m) (_hb : 16 ≤ b) (_par : b%2 = 0)
    (ht : t < m) (_tlo : t < b) (ne : t ≠ 3)
    (ng : ev b 3 p ≠ []) (free : ∀ q ∈ ev b 3 p, ev b t q ≠ []) :
    Pref b m 3 t (ev b 3 p) := by
  have defn : ev b 3 = row b 1 1 0 [] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : i%2=1 := by omega
    have iq : (i+1)%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).1
    · simp [rate,ip,iq,show family 3 = core by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

theorem small4 {b m t p : Nat} (hm : 10 ≤ m) (_hb : 16 ≤ b) (_par : b%2 = 0)
    (ht : t < m) (_tlo : t < b) (ne : t ≠ 4)
    (ng : ev b 4 p ≠ []) (free : ∀ q ∈ ev b 4 p, ev b t q ≠ []) :
    Pref b m 4 t (ev b 4 p) := by
  have defn : ev b 4 = row b 2 1 0 [] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : (i+1)%2=1 := by omega
    have iq : i%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).2
    · simp [rate,ip,iq,show family 4 = core by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h

theorem small5 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (_tlo : t < b) (ne : t ≠ 5)
    (ng : ev b 5 p ≠ []) (free : ∀ q ∈ ev b 5 p, ev b t q ≠ []) :
    Pref b m 5 t (ev b 5 p) := by
  have defn : ev b 5 = row b 2 3 0 [[b-2]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : (i+3)%2=1 := by omega
    have iq : i%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).2
    · simp [rate,ip,iq,show family 5 = core by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_b1 hm _ (family_ok ht)
    rw [show [b-2] = [B b 1] by simp [A,B] <;> omega]
    simp only [isum,wb_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 5 = core by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega

theorem small6 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (tlo : t < b) (ne : t ≠ 6)
    (ng : ev b 6 p ≠ []) (free : ∀ q ∈ ev b 6 p, ev b t q ≠ []) :
    Pref b m 6 t (ev b 6 p) := by
  have defn : ev b 6 = row b 2 0 7 [[b-4,b-2],[b-6,b-1]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    apply prior _ (by decide)
    have h := old_b2 hm _ (family_ok ht) (i:=((b-i)/2)) (by omega)
    apply rearrange h
    · simp [isum,Pair,rate,show i%2=0 by omega,show family 6 = neg by rfl,wa,wb,
      show ((b-i)/2) ≠ 1 by omega,show ((b-i)/2) ≠ 2 by omega,show ((b-i)/2) ≠ 3 by omega]
    · simp [isum,Pair,rate,show i%2=0 by omega]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_yz hm _ (family_ok ht) (i:=2) (by decide) (fun d e => free (b-4) (by simp) (no_B (i:=2) hb par tlo e (by decide)))
    rw [show [b-4,b-2] = [B b 2,B b 1] by simp [A,B] <;> omega]
    simp only [isum,wb_ok (i:=2) par (by omega),wb_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 6 = neg by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
  · rw [h] at free ⊢
    have ip : (b-1)%2=1 := by omega
    have iq : (b-6)%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).2
    · simp [rate,ip,iq,show family 6 = neg by rfl,wa,wb,show (b-(b-6))/2=3 by omega] <;> omega
    · simp [Range];omega

theorem small7 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (tlo : t < b) (_ne : t ≠ 7)
    (ng : ev b 7 p ≠ []) (free : ∀ q ∈ ev b 7 p, ev b t q ≠ []) :
    Pref b m 7 t (ev b 7 p) := by
  have defn : ev b 7 = row b 1 0 6 [[b-1],[2,b-5,b-3]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    apply prior _ (by decide)
    have h := old_a4 hm _ (family_ok ht) (i:=((b+1-i)/2)) (by omega)
    apply rearrange h
    · simp [isum,Pair,rate,show i%2=1 by omega,show family 7 = seven by rfl,wa,wb,
      show ((b+1-i)/2) ≠ 1 by omega,show ((b+1-i)/2) ≠ 2 by omega,show ((b+1-i)/2) ≠ 3 by omega]
    · simp [isum,Pair,rate,show i%2=1 by omega]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_a1 hm _ (family_ok ht)
    rw [show [b-1] = [A b 1] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 7 = seven by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_v hm _ (family_ok ht) (i:=(b-2)/2) (by omega) (no_V hb par tlo (free 2 (by simp)))
    rw [show [2,b-5,b-3] = [B b ((b-2)/2),A b 3,A b 2] by simp [A,B] <;> omega]
    simp only [isum,wb_ok (i:=((b-2)/2)) par (by omega),wa_ok (i:=3) par (by omega),wa_ok (i:=2) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 7 = seven by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega

theorem small8 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (_tlo : t < b) (ne : t ≠ 8)
    (ng : ev b 8 p ≠ []) (free : ∀ q ∈ ev b 8 p, ev b t q ≠ []) :
    Pref b m 8 t (ev b 8 p) := by
  have defn : ev b 8 = row b 1 7 0 [[b-5],[b-7,b-3,b-1]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : i%2=1 := by omega
    have iq : (i+7)%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).1
    · simp [rate,ip,iq,show family 8 = pos by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_a3 hm _ (family_ok ht)
    rw [show [b-5] = [A b 3] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=3) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 8 = pos by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_w hm _ (family_ok ht)
    rw [show [b-7,b-3,b-1] = [A b 4,A b 2,A b 1] by simp [A,B] <;> omega]
    simp only [isum,wa_ok (i:=4) par (by omega),wa_ok (i:=2) par (by omega),wa_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 8 = pos by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega

theorem small9 {b m t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2 = 0)
    (ht : t < m) (tlo : t < b) (ne : t ≠ 9)
    (ng : ev b 9 p ≠ []) (free : ∀ q ∈ ev b 9 p, ev b t q ≠ []) :
    Pref b m 9 t (ev b 9 p) := by
  have defn : ev b 9 = row b 2 7 0 [[b-6,b-2]] := rfl
  rw [defn] at ng free ⊢
  rcases which ng with ⟨i,reg,hg⟩|h
  · rw [hg]
    unfold Regular at reg
    have ip : (i+7)%2=1 := by omega
    have iq : i%2=0 := by omega
    apply (pair (b:=b) hm ht ne ip iq ?_ ?_).2
    · simp [rate,ip,iq,show family 9 = core by rfl,wa,wb] <;>
        first | omega | (split <;> omega)
    · simp [Range];omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  · rw [h] at free ⊢
    apply prior _ (by decide)
    have hcost := old_yz hm _ (family_ok ht) (i:=3) (by decide) (fun d e => free (b-6) (by simp) (no_B (i:=3) hb par tlo e (by decide)))
    rw [show [b-6,b-2] = [B b 3,B b 1] by simp [A,B] <;> omega]
    simp only [isum,wb_ok (i:=3) par (by omega),wb_ok (i:=1) par (by omega),Int.add_zero]
    apply rearrange hcost
    · simp [wa,wb,show family 9 = core by rfl,show b/2≠1 by omega,show b/2≠2 by omega,show b/2≠3 by omega] <;> omega
    · omega
end Rigid.EvenStrip
