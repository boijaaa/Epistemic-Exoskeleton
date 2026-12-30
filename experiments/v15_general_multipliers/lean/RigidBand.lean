import RigidLinear

/-!
Reduce a pair by shrinking the room on either side by two. Stop at
the smallest base of its parity, or as soon as both sides are short.
The retained room of at least eight on a side which has shrunk protects
the six exceptional columns. Affine comparison then handles all lifts.
-/
namespace Rigid
open Multiplication (allBelow allBelow_iff)

private theorem reduce {B b i d : Nat} (hb : B ≤ b) (hi : i+d < b) :
    ∃ a c x y : Nat, i = a+2*x ∧ b = c+2*x+2*y ∧ a+d < c ∧
      B ≤ c ∧ (c < B+2 ∨ a < 10 ∧ c < a+d+10) ∧
      (a < 8 → x = 0) ∧ (c < a+d+8 → y = 0) := by
  induction b using Nat.strongRecOn generalizing i with
  | ind b ih =>
    by_cases stop : b < B+2 ∨ i < 10 ∧ b < i+d+10
    · exact ⟨i,b,0,0,rfl,rfl,hi,hb,stop,fun _ => rfl,fun _ => rfl⟩
    by_cases left : 10 ≤ i
    · obtain ⟨a,c,x,y,ip,bp,ac,bc,st,fx,fy⟩ :=
        ih (b-2) (by omega) (i := i-2) (by omega) (by omega)
      exact ⟨a,c,x+1,y,by omega,by omega,ac,bc,st,by intro h; have := fx h; omega,fy⟩
    · obtain ⟨a,c,x,y,ip,bp,ac,bc,st,fx,fy⟩ :=
        ih (b-2) (by omega) (i := i) (by omega) (by omega)
      exact ⟨a,c,x,y+1,ip,by omega,ac,bc,st,fx,by intro h; have := fy h; omega⟩

def moving (i j : Nat) : Nat → Ray :=
  fun p => (p, decide (8 ≤ i), decide (j < 8))

def baseTest (M : Matrix) (B m r d c a : Nat) : Bool :=
  if a < 8 ∧ c < a+d+8 then checkOne M B c m r (Pair a d)
  else checkRay M B c m r ((Pair a d).map (moving a (c-(a+d))))

def bandTest (M : Matrix) (B m r lo d tail : Nat) : Bool :=
  allBelow (B+20+d) (fun c =>
    if B ≤ c ∧ c%2 = B%2 then
      allBelow c (fun a =>
        if (c < B+2 ∨ a < 10 ∧ c < a+d+10) ∧ lo ≤ a ∧ a%2 = lo%2 ∧ a+d+tail < c
        then baseTest M B m r d c a else true)
    else true)

theorem band {B b lo d tail m r : Nat} {M : Matrix}
    (tiny : lo ≤ 8 ∧ tail < 8)
    (hb : B ≤ b) (par : b%2 = B%2)
    (h : bandTest M B m r lo d tail = true)
    (i : Nat) (reg : Regular b lo d tail i) :
    Cheapest (wt M B b) m r (Pair i d) := by
  unfold Regular at reg
  obtain ⟨a,c,x,y,ip,bp,ac,bc,small,fx,fy⟩ :=
    reduce (i:=i) (d:=d) hb (by omega)
  have left : 8 ≤ a ∨ x = 0 := by omega
  have right : a+d+8 ≤ c ∨ y = 0 := by omega
  have pc : c%2 = B%2 := by omega
  have lim : c < B+20+d := by omega
  have s := allBelow_iff.mp h c lim
  rw [if_pos ⟨bc,pc⟩] at s
  have t := allBelow_iff.mp s a (by omega)
  rw [if_pos (show (c < B+2 ∨ a < 10 ∧ c < a+d+10) ∧ lo ≤ a ∧ a%2 = lo%2 ∧ a+d+tail < c from
    ⟨small,by omega,by omega,by omega⟩)] at t
  unfold baseTest at t
  split at t
  · rw [show i=a by omega,show b=c by omega]
    exact one t
  have u (p : Nat) : shift x y (moving a (c-(a+d)) p) = p+2*x := by
    simp only [moving, shift, decide_eq_true_eq]
    split <;> split <;> omega
  have eq : ((Pair a d).map (moving a (c-(a+d)))).map (shift x y) = Pair i d := by
    by_cases hd : d = 0
    · subst d; simp only [Pair,if_true,List.map_cons,List.map_nil,u,ip]
    · simp only [Pair,hd,if_false,List.map_cons,List.map_nil,u,ip,show a+d+2*x=a+2*x+d by omega]
  rw [bp,←eq]
  exact ray t x y
end Rigid
