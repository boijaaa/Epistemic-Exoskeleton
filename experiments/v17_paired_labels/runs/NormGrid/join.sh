set -eu
echo '/- NormGrid, Lean 4.32.0. LANA 684d7466511692c69f7c5fe4e5a206d55c694320.
   Independent exterior estimates and conditional implications. -/
import Mathlib.LinearAlgebra.Lagrange' > NormGrid.lean
cat CurveShift.lean >>NormGrid.lean
for name in Inter Sign Integral Scout Shell Volume Close Two Limit Measure; do
    echo
    sed '/^import /d' math/"$name".lean
done > New.part
python -B checks.py >>New.part
cat New.part >>NormGrid.lean
