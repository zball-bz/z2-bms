#!/usr/bin/env bash
# Run from a fresh checkout, with elan, git, and Python 3.9+ available.
set -euo pipefail
cd "$(dirname "$0")/.."

# Keep the lockfile; do not update upstream pins when preparing sources.
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake env true
pkg=.lake/packages
gen="$pkg/bms_row_bounds/bms-bounds/Upper/prepare.py"
python3 "$gen" "$pkg/z2_eq_bm4"
python3 "$gen" --check "$pkg/z2_eq_bm4"

lake exe cache get Mathlib.Computability.Primrec.List Mathlib.Computability.RE \
  Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family \
  Mathlib.SetTheory.Ordinal.Veblen Mathlib.SetTheory.Ordinal.Rank Mathlib.SetTheory.ZFC.Ordinal Mathlib.Tactic.DeriveCountable
lake --wfail build
