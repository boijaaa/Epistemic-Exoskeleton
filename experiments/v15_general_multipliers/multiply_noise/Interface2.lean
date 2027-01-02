import Interface
namespace Multiply
variable {b m k : Nat} {M : Machine b m} {j : Fin m} {P : Row b m}
structure Pins (z : Fin m) (T : Row b m) (D : Design M k j (j=z ∧ rowOut M P=z) P) : Prop where
  endrow : j=z → D.F=T
  safeA : j=z → M.step z D.a ≠ T.1
  safeD : j=z → rowOut M P ≠ z → M.step z D.d ≠ T.1
  zeroDig : j=z → rowOut M P=z → D.p.val=0
  firstDig : j=z → rowOut M P ≠ z → D.p=P.2
  lastPeak : j=z → rowOut M P ≠ z → Peak D.B
  fixedDig : j≠z → rowOut M P=z → D.p=P.2
  front : j≠z → rowOut M P ≠ z → Peak (j,D.p)
  firstPeak : j≠z → rowOut M P ≠ z → ∀ A, Peak A → rowOut M A=j → A.1≠j → D.F=A
