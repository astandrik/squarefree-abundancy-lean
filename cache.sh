#!/bin/sh
# Obtain the mathlib imports used by the modules and by the optional driver.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
lake exe cache get Mathlib.NumberTheory.FactorisationProperties \
  Mathlib.NumberTheory.ArithmeticFunction.Misc Mathlib.Algebra.BigOperators.Finsupp.Basic \
  Mathlib.Tactic.Abel Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.NumberTheory.LSeries.PrimesInAP \
  Mathlib.Data.Rat.Lemmas Mathlib.Data.Finset.Sort
