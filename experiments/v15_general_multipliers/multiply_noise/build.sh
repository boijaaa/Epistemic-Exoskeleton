#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -s unlimited || true
lean --version
make -j "${JOBS:-4}" all
