import EvenWeights
namespace Rigid.EvenStrip
open Kind

theorem old_a1 {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (0) (wa m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_a2 {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (-P m) (wa m 2 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_a3 {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (-P m) (wa m 3 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_a4 {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) {i : Nat} (hi : 4 ≤ i) :
    Margin k (-H m) (wa m i k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_b1 {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (0) (wb m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_b2 {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) {i : Nat} (hi : 2 ≤ i) :
    Margin k (-K m) (wb m i k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_p {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (T m - P m) (wa m 3 k + wa m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_q {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (T m - P m) (wa m 2 k + wa m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_w {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    Margin k (T m - 2*P m) (wa m 4 k + wa m 2 k + wa m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_u {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) {i : Nat} (hi : 4 ≤ i) (he : k ≠ core ∧ k ≠ seven ∧ ∀ d, k ≠ down d) :
    Margin k (3*K m) (wa m i k + wb m 1 k + wa m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_v {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) {i : Nat} (hi : 4 ≤ i) (he : k ≠ pos ∧ ∀ d, k ≠ up d) :
    Margin k (H m+2*(T m-P m)+2*m+1) (wb m i k + wa m 3 k + wa m 2 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))


theorem old_yz {m : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) {i : Nat} (hi : 2 ≤ i) (he : ∀ d, k ≠ down d) :
    Margin k (0) (wb m i k + wb m 1 k) := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [Margin,wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> omega))

end Rigid.EvenStrip
