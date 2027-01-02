#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="."
lean --version
for name in any_base Parity BoundaryArithmetic BoundaryBridge BoundaryPins BoundaryTwenty BoundaryFour Grading Small Naming Cost Omit Degree PairPivot Pure Boundary Arbitrary ProductGraph ShortestBFS Transfer Weight Bounds Certificate CrossCheck Smoke Profile All Cover Compact CompactPower Reduction Chains Circuit Representatives HallCount HallMatching LocalBound Reindex Slots PairPlan Assemble Converse EvenSlots EvenPlan EvenUniform EvenBalance EvenAssemble EvenConverse Cut Packing; do
  echo "Checking ${name}.lean"
  lean -j 2 -o "${name}.olean" "${name}.lean"
done
