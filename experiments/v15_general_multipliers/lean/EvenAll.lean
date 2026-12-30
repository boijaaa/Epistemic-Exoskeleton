import EvenInitial
namespace Rigid.EvenStrip
open Kind Wide

/-- Compare all old and new blocks. The first potential fixes the large
    end groups C,D. On the remaining ties the distance potential isolates
    the new pair rows. The only ties left are inside the original ten. -/
theorem preference {b m r t p : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b)
    (par : b%2=0) (mb : m ≤ b) (hr : r < m) (ht : t < m) (ne : t ≠ r)
    (ng : ev b r p ≠ []) (free : ∀ q ∈ ev b r p, ev b t q ≠ []) :
    Pref b m r t (ev b r p) := by
  by_cases old : r < 10
  · have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact small0 hm hb par ht (by omega) ne ng free
    · exact small1 hm hb par ht (by omega) ne ng free
    · exact small2 hm hb par ht (by omega) ne ng free
    · exact small3 hm hb par ht (by omega) ne ng free
    · exact small4 hm hb par ht (by omega) ne ng free
    · exact small5 hm hb par ht (by omega) ne ng free
    · exact small6 hm hb par ht (by omega) ne ng free
    · exact small7 hm hb par ht (by omega) ne ng free
    · exact small8 hm hb par ht (by omega) ne ng free
    · exact small9 hm hb par ht (by omega) ne ng free
  have big : 5 ≤ r/2 ∧ r/2 < m := by omega
  have rem : 2*(r/2) ≤ b := by omega
  have non : 2*(r/2)-1 ≠ 0 := by omega
  by_cases even : r % 2 = 0
  · have typ : family r = up (r/2) := by simp [family,old,even]
    simp only [ev,old,if_false,even,if_true] at ng ⊢
    rcases which ng with ⟨i,reg,hg⟩|h
    · rw [hg]
      unfold Pair; unfold Regular at reg
      have ip : i%2=1 := by omega
      have iq : (i+(2*(r/2)-1))%2=0 := by omega
      rw [if_neg non]
      apply (pair (b:=b) hm ht ne ip iq ?_ ?_).1
      · simp [rate,ip,iq,typ,wa,wb,show (b+1-i)/2≠1 by omega,show ¬(b+1-i)/2≤3 by omega]; omega
      · simp [Range,offset,base,old,even];omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rw [h]
      left
      rw [costC par big.1 rem,costC par big.1 rem,typ]
      exact up_win big hm _ (family_ok ht) (fun e => ne (by have := up_eq e; omega))
  · have typ : family r = down (r/2) := by simp [family,old,even]
    simp only [ev,old,if_false,even] at ng ⊢
    rcases which ng with ⟨i,reg,hg⟩|h
    · rw [hg]
      unfold Pair; unfold Regular at reg
      have ip : (i+(2*(r/2)-1))%2=1 := by omega
      have iq : i%2=0 := by omega
      rw [if_neg non]
      apply (pair (b:=b) hm ht ne ip iq ?_ ?_).2
      · simp [rate,ip,iq,typ,wa,wb,show (b-i)/2≠1 by omega]; omega
      · simp [Range,offset,base,old,even];omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rw [h]
      left
      rw [costD par big.1 rem,costD par big.1 rem,typ]
      exact dn_win big hm _ (family_ok ht) (fun e => ne (by have := down_eq e; omega))

theorem even_all {m b : Nat} (hm : 10 ≤ m) (hb : 16 ≤ b) (par : b%2=0) (mb : m ≤ b)
    (zero : ∀ r, r < m → ev b r 0 = [])
    (cert : ∀ r, r < m → ∀ p, p < b → Safe ev b r p) : Valid ev b m := by
  refine ⟨fun r hr => ⟨zero r hr,fun p hp => (cert r hr p hp).2⟩,?_⟩
  intro N inside inj anchor same
  have alt (r : Nat) (hr : r < m) (p : Nat) (hp : p < b) (e : ev b r p ≠ []) (ne : N p r ≠ r) :
      Pref b m r (N p r) (ev b r p) := by
    apply preference hm hb par mb hr (inside p hp r hr) ne e
    intro q hq eq
    have hq' := ((cert r hr p hp).2.2 q hq).1
    have id := anchor _ (inside p hp r hr) _ hq' eq
    apply ne
    exact inj _ hq' _ _ (inside p hp r hr) hr (id.trans (same _ hr _ hp _ hq))
  have e1 := layer (rate b m) N cert inside inj anchor same (by
    intro r hr p hp h
    by_cases ne : N p r = r
    · rw [ne]; exact Int.le_refl _
    have cmp := alt r hr p hp h ne
    unfold Pref at cmp; omega)
  have e2 := layer gap N cert inside inj anchor same (by
    intro r hr p hp h
    by_cases ne : N p r = r
    · rw [ne]; exact Int.le_refl _
    have cmp := alt r hr p hp h ne
    have := e1 p hp r hr
    unfold Pref at cmp; omega)
  have residual (p : Nat) (hp : p < b) (r : Nat) (hr : r < m) :
      N p r = r ∨ (r < 10 ∧ N p r < 10) := by
    by_cases h : ev b r p = []
    · exact Or.inl (anchor _ hr _ hp h)
    by_cases eq : N p r = r
    · exact Or.inl eq
    have cmp := alt r hr p hp h eq
    have := e1 p hp r hr
    have := e2 p hp r hr
    unfold Pref at cmp; omega
  have core_ok := (valid_even hb par).2 N
    (fun p hp r hr => by have := residual p hp r (by omega); omega)
    (fun p hp r t hr ht => inj p hp r t (by omega) (by omega))
    (fun r hr p hp e => anchor r (by omega) p hp (by rw [ev_initial hr];exact e))
    (fun r hr p hp q hq => same r (by omega) p hp q (by rw [ev_initial hr];exact hq))
  intro p hp r hr
  rcases residual p hp r hr with h|⟨h,_⟩
  · exact h
  · exact core_ok p hp r h

#print axioms even_all
end Rigid.EvenStrip

namespace Wide
open Rigid

/-- §6 in all even bases from 16 on. This establishes rigidity of the
    actual partition, with no assumption about an assignment of digits,
    representative counts, or an existence oracle. -/
theorem valid_ev {b m : Nat} (lo : 16 ≤ b) (par : b%2=0) (mb : m ≤ b) : Valid ev b m := by
  have z : ∀ n, 10 ≤ n → n ≤ b → Valid ev b n := fun n h hn =>
    EvenStrip.even_all h lo par hn
      (fun r hr => (safe lo par (show r < b by omega)).1)
      (fun r hr => (safe lo par (show r < b by omega)).2)
  by_cases h : 10 ≤ m
  · exact z _ h mb
  exact submatrix (z 10 (by decide) (by omega)) (fun r => r)
    (fun r _ => by show r < 10; omega) (fun _ _ _ _ e => e)

#print axioms valid_ev
end Wide
