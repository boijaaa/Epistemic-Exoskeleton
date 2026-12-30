import Representatives
import Owner
import Quota
import Asymptotic
import Arbitrary

/-! §4. 代表の構成、数字の全単射、名前の一意性、オイラー閉路を接続する。
    例題の存在も、最短長の両側評価も、条件付きの補題にせずここで証明する。 -/
namespace General
open Multiplication

variable {m a b : Nat}

theorem family (hm : 2 ≤ m) (ha : m ≤ a) (k : Nat) :
    let b := a + m*(2*k)
    ∃ w, w.length = 1 + 2*m*b - (m + m*(m*k)) ∧
      EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ w := by
  have pos : 0 < m := by omega
  obtain ⟨D,hd,_,_,mem⟩ := DigitLift.assignment pos ha k
  obtain ⟨f,anchor,same,idem,wide,fixes,rig⟩ :=
    Greedy.owner hm ha (Nat.le_add_right a (m*(2*k))) hd
  exact Representatives.realize pos (by omega) f anchor same idem wide rig
    (DigitLift.rep_quota pos ha D hd mem f fixes)

def base (m b : Nat) := m + (b-m)%(2*m)
def upper (m b : Nat) := 1+2*m*b-m-m*((b-base m b)/2)

private theorem from_parts (hm : 2 ≤ m) (ha : m ≤ a) (hb : m ≤ b)
    (k : Nat) (e : b = a + m*(2*k)) :
    ∃ w, w.length = 1+2*m*b-m-m*((b-a)/2) ∧
      EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w := by
  subst b
  have eq : (a + m*(2*k) - a)/2 = m*k := by
    rw [Nat.add_sub_cancel_left,Nat.mul_left_comm m 2 k]
    omega
  rw [eq,Nat.sub_sub]
  exact family hm ha k

theorem construct (hm : 2 ≤ m) (hb : m ≤ b) :
    ∃ w, w.length = upper m b ∧
      EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩ w := by
  obtain ⟨ha,_,e,_⟩ := DigitLift.decompose (by omega : 0 < m) hb
  exact from_parts hm ha hb _ e

/-- すべての b ≥ m ≥ 2 に対する最短長 L の評価。
    d>0 かつ b≥3dm なら、L/(mb) と 3/2 の差は 1/(2d) 以下。 -/
theorem main (hm : 2 ≤ m) (hb : m ≤ b) :
    ∃ L, Shortest (EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩) L ∧
      L ≤ upper m b ∧ 3*m*b ≤ 2*L+1 ∧ 2*L ≤ 3*m*b+3*m*m ∧
      ∀ d : Nat, 0 < d → 3*d*m ≤ b →
        d * (↑(2*L) - (↑(3*m*b) : Int)).natAbs ≤ m*b := by
  let E := EnoughByAnswer (times b m (by omega) hb) ⟨0,by omega⟩
  have makes := construct hm hb
  obtain ⟨L,short⟩ := Arbitrary.shortest_exists E _ makes
  have up : L ≤ upper m b := by
    obtain ⟨w,e,ok⟩ := makes
    rw [← e]
    exact short.1 w ok
  have lim := Asymptotic.bounds hm hb short up
  exact ⟨L,short,up,lim.1,lim.2,Asymptotic.convergence hm hb short up⟩

#print axioms family
#print axioms construct
#print axioms main
end General
