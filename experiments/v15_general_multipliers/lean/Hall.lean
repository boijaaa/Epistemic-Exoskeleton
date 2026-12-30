import HallRealize

/-!
§8. 最短桁数と最大組数。

m ≥ 9, b ≥ 64m² では、一意な分割の最大組数 G に対し、最短桁数は
1 + 2mb − G となる。基数の有限検査や確率論の公理を必要としない。
一様な置換の間で桁を交換して悪い置換の個数を比較する。
-/
namespace Coverage
open Multiplication
variable {b m G : Nat}

/-- 最大の一意な分割には第4節の一般構成から得られる組数が下限として使える。 -/
theorem many (hm : 2 ≤ m) (hb : m ≤ b)
    (upper : ∀ t, Flow.GroupCount b m t → t ≤ G) : m*b ≤ 2*G+3*(m*m) := by
  obtain ⟨L,⟨_,w,hw,ok⟩,_,_,h,_⟩ := General.main hm hb
  have low := Flow.max_lower hm hb upper ok
  rw [hw,Nat.mul_assoc 2] at low
  rw [Nat.mul_assoc 3 m b,Nat.mul_assoc 3 m m] at h
  omega

/-- 最大組数 G が与えられたときの等式。 -/
theorem exact_of_maximum (hm : 9≤m) (hb : 64*m*m≤b) (hmb : m≤b)
    (atG : Flow.GroupCount b m G) (upper : ∀ t, Flow.GroupCount b m t → t ≤ G) :
    Shortest (EnoughByAnswer (times b m (by omega) hmb) ⟨0,by omega⟩) (1+2*m*b-G) := by
  obtain ⟨f,R,p,hg,names,e⟩ := atG
  have hrig : ∀ σ : Fin b → Fin m → Fin m, (∀ r, σ p r = r) →
      (∀ q r t, σ q r = σ q t → r=t) →
      (∀ r i j, f (r,i) = f (r,j) → σ i r = σ j r) → ∀ q r, σ q r = r := by
    intro σ h0 hd hs
    apply names σ h0 hd
    intro x
    have h := hs x.1 x.2 (f x).2 (by
      have he := hg.fixed _ (hg.mem x)
      have eq : (x.1,(f x).2) = f x := Prod.ext (hg.same x).symm rfl
      rw [eq,he])
    rw [hg.same];exact h
  let P : Partition b m := ⟨f,R,hg,p,hrig⟩
  have eG : P.G = G := e
  have hG : m*b ≤ 2*P.G+3*(m*m) := by
    rw [eG];exact many (by omega) hmb upper
  obtain ⟨f',q,a,i,w,n,bal⟩ := P.balanced hm hb hmb hG
  exact Flow.max_exact (by omega) hmb upper f' q a i w n ⟨bal.1.trans eG,bal.2⟩

/-- 第8節の主定理。G は一意な分割の最大組数である。
    その最大値の存在も含め、仮定は倍率と基数の二つの不等式のみ。 -/
theorem maximum_formula (hm : 9 ≤ m) (hb : 64*m*m ≤ b) :
    ∃ G, Flow.GroupCount b m G ∧ (∀ t, Flow.GroupCount b m t → t ≤ G) ∧
      Shortest (EnoughByAnswer (times b m (by omega)
        (by have t := Nat.mul_le_mul_left (64*m) hm;rw [Nat.mul_comm _ 9] at t;omega))
        ⟨0,by omega⟩) (1+2*m*b-G) := by
  have hmb : m ≤ b := by
    have t := Nat.mul_le_mul_left (64*m) hm
    rw [Nat.mul_comm _ 9] at t;omega
  obtain ⟨G,a,u⟩ := Flow.max_exists (by omega) hmb
  exact ⟨G,a,u,exact_of_maximum hm hb hmb a u⟩

#print axioms many
#print axioms exact_of_maximum
#print axioms maximum_formula
end Coverage
