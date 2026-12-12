#!/bin/sh
# Use the shipped lockfile and cached external dependencies, or run cache.sh first.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
lake build
lake --no-build build
lake env sh -eu <<'CHECK'
lean --version
python3 -Bu check_lean.py
leanchecker -v Basis Inverse Fibers AllFibers Denominators
lean --run Run.lean 12 5
lean --run Run.lean 7 4
lean --run Run.lean --fiber 133
lean --run Run.lean --count 133
python3 -Bu check_examples.py --in-env
CHECK
