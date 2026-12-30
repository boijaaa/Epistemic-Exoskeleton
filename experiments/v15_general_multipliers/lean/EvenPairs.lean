import EvenCosts
namespace Rigid.EvenStrip
open Kind

def offset (r : Nat) : Int :=
  if r < 10 then 0 else if r%2=0 then 2*((r/2:Nat):Int)-8 else 8-2*((r/2:Nat):Int)
def base (r : Nat) : Int :=
  if r < 10 then 0 else if r%2=0 then 7 else -7
def gap (r p : Nat) : Int :=
  let v := offset r
  if p%2=1 then v*v + 2*v*(base r + p) else -(2*v*p)
def price (r : Nat) (z : Int) : Int := offset r * offset r - 2 * offset r * (z-base r)

def Pref (b m r t : Nat) (g : List Nat) : Prop :=
  isum (rate b m r) g < isum (rate b m t) g ∨
  (isum (rate b m r) g = isum (rate b m t) g ∧
   (isum (gap r) g < isum (gap t) g ∨
    (isum (gap r) g = isum (gap t) g ∧ r < 10 ∧ t < 10)))

def Range (r : Nat) (z : Int) :=
  if r < 10 then -7 ≤ z ∧ z ≤ 7 else z = offset r + base r

theorem offsets (r : Nat) (hr : 10 ≤ r) :
    (base r = 7 ∧ 0 < offset r) ∨ (base r = -7 ∧ offset r < 0) := by
  simp only [base,offset,show ¬r < 10 by omega,if_false]
  split <;> omega

theorem gap_rate {p q : Nat} (hp : p%2=1) (hq : q%2=0) (r : Nat) :
    gap r p + gap r q = price r ((q:Int)-p) := by
  simp [gap,hp,hq,price]
  rw [Int.mul_add,Int.mul_sub,Int.mul_sub]; omega

theorem gap_old {r : Nat} (h : r < 10) (l : List Nat) : isum (gap r) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [isum,ih]; simp [gap,offset,h]

theorem price_zero {r : Nat} (h : r<10) (z : Int) : price r z = 0 := by simp [price,offset,h]

theorem positive {r : Nat} {z : Int} (hr : 10 ≤ r)
    (hi : (base r = 7 → z ≤ 7) ∧ (base r = -7 → -7 ≤ z)) :
    0 < price r z := by
  unfold price
  rcases offsets _ hr with ⟨e,h⟩|⟨e,h⟩
  · have sq := Int.mul_pos h h
    have := Int.mul_nonneg (show 0 ≤ 2*offset r by omega) (show 0 ≤ base r-z by omega)
    rw [Int.mul_sub] at this ⊢
    omega
  · have sq := Int.mul_pos (show 0 < -offset r by omega) (show 0 < -offset r by omega)
    have := Int.mul_nonneg (show 0 ≤ -(2*offset r) by omega) (show 0 ≤ z-base r by omega)
    simp at sq this
    omega

theorem win_pair {r t : Nat} (ne : t≠r) (z : Int) (h : Range r z) :
    price r z < price t z ∨ (price r z = price t z ∧ r<10 ∧ t<10) := by
  unfold Range at h
  split at h
  · rename_i hr
    rw [price_zero hr]
    by_cases ht : t < 10
    · rw [price_zero ht]; omega
    exact Or.inl (positive (by omega) (by omega))
  rename_i hr
  left
  have neg : price r z < 0 := by
    have nz : offset r ≠ 0 := by have := offsets r (by omega); omega
    have l := square (offset r) 0 (Ne.symm nz)
    unfold price
    rw [show z-base r = offset r by omega]
    simpa using l
  by_cases ht : t < 10
  · rw [price_zero ht]; omega
  by_cases e : base t = base r
  · have dn : offset t ≠ offset r := by
      simp only [base,offset,hr,ht,if_false] at e ⊢
      split at e <;> split at e <;> split <;> omega
    unfold price
    rw [e,show z-base r = offset r by omega]
    exact square _ _ dn
  have := offsets r (by omega)
  have := offsets t (by omega)
  have := positive (r:=t) (z:=z) (by omega) (by omega)
  omega

theorem pair_low {m i j : Nat} (hm : 10 ≤ m) (k : Kind) (hk : Ok m k) :
    0 ≤ wa m i k + wb m j k := by
  have sz := sizes hm
  cases k
  all_goals simp only [Ok] at hk
  all_goals try have _hx := up_size hk
  all_goals try have _hy := dn_size hk hm
  all_goals simp [wa,wb,ca,P,T,H] at *
  all_goals first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))

theorem pair {m r t b p q : Nat} (hm : 10 ≤ m) (ht : t < m) (ne : t ≠ r)
    (hp : p%2=1) (hq : q%2=0)
    (zero : rate b m r p + rate b m r q = 0)
    (h : Range r ((q:Int)-p)) :
    Pref b m r t [p,q] ∧ Pref b m r t [q,p] := by
  have lo : 0 ≤ rate b m t p + rate b m t q := by
    simp only [rate,hp,hq,if_true,show 0≠1 by decide,if_false]
    exact pair_low hm _ (family_ok ht)
  have z := win_pair ne _ h
  rw [←gap_rate hp hq,←gap_rate hp hq] at z
  simp only [Pref,isum]
  omega

theorem prior {m b r t : Nat} (g : List Nat) (hr : r < 10)
    (h : Margin (family t) (isum (rate b m r) g) (isum (rate b m t) g)) :
    Pref b m r t g := by
  by_cases e : isum (rate b m r) g = isum (rate b m t) g
  · have ht := initial (h.2 e)
    exact Or.inr ⟨e, Or.inr ⟨(gap_old hr g).trans (gap_old ht g).symm,hr,ht⟩⟩
  · left; have := h.1; omega
end Rigid.EvenStrip
