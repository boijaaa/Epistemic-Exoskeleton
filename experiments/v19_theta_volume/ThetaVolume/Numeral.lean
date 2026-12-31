import Std

/- Kernel checks on the numerical certificate used in the paper proof.
   Primality from these checks uses the quadratic-algebra argument in ThetaFinal.md. -/
namespace ThetaCertificate

def c : Nat := 10063987
def b : Nat := 32 * c
def A : Nat := 13^261
def T : Nat := A*b-1

def quad (modulus : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1,0)
  | n+1, e =>
    let z := quad modulus n (e / 2)
    let x := (z.1*z.1 + 3*z.2*z.2) % modulus
    let y := (2*z.1*z.2) % modulus
    if e%2 == 0 then (x,y)
    else ((2*x+3*y)%modulus,(x+2*y)%modulus)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

theorem certificate :
    T+1 = A*b ∧ (T+1) < 2^1024 ∧
    10^299 ≤ T ∧ T < 10^300 ∧
    (T+1)%64 = 32 ∧ (T+1)%1155 = 2 ∧ b%13 = 1 ∧
    T%2 = 1 ∧ T%3 = 1 ∧
    (A-1)^2 > T ∧ b*c < 13^14 ∧
    A^3 > 13^205*(c*T)^2 ∧
    3173^2 > c ∧
    quad T 1024 (T+1) = (1,0) ∧
    Nat.gcd (quad T 1024 ((T+1)/13)).2 T = 1 := by
  decide +kernel

def trial : Nat → Bool
  | 0 => true
  | n+1 => (c % (n+2) != 0) && trial n

theorem trialCheck : trial 3172 = true := by
  decide +kernel

#print axioms certificate
#print axioms trialCheck

end ThetaCertificate
