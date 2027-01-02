#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -s unlimited || true
export LEAN_PATH=.
for mod in Carry Base Sound General Cert Result
do
  lean -s 262144 -o "$mod.olean" "./$mod.lean"
done
