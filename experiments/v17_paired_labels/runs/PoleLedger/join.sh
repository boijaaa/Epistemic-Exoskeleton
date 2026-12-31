#!/bin/sh
set -eu
set -- Pole Arch Content Grid Recovery Bridge Support Final Probe Decode
{
  for unit; do
    printf '\n/- PoleLedger module %s -/\n' "$unit"
    sed '/^import /d' "math/$unit.lean"
  done
  printf '\n'
  python3 -B checks.py "$@"
} > New.part
{
  printf '%s\n' '/- PoleLedger. Lean 4.32.0 with LANA 684d7466511692c69f7c5fe4e5a206d55c694320.' '   NormGrid is included below. The new results start at PoleLedger module Pole.' '   Original LANA and adapted results retain their source credits. Conditional applications only. -/'
  cat NormGrid.lean New.part
} > PoleLedger.lean
