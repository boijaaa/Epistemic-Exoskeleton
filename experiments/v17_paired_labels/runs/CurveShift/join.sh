set -eu
echo '/- CurveShift.lean, Lean 4.32.0. LANA 684d7466511692c69f7c5fe4e5a206d55c694320. -/' > CurveShift.lean
echo 'import Iut.Arakelov.QPilot
import Iut.NumberTheory.SixExponentials.LogPrimes
import Iut.Tripod.StableOdd
import Iut.Tripod.TwoAdic
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ' >> CurveShift.lean
cat ThetaJoint.lean >> CurveShift.lean
for f in math/{Balance,Reduction,Realize,Scope,Complete,Primes,Target,Repair}.lean; do
  if test -f "$f"; then sed '/^import /d' "$f"; echo; fi
done > New.part
cat New.part >> CurveShift.lean
