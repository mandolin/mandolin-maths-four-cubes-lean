#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake exe cache get Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Int.ModEq Mathlib.Data.Nat.Prime.Int Mathlib.RingTheory.Coprime.Lemmas Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith
lake build FourCubes Solution
python3 scripts/audit_axioms.py
# Challenge has exactly two intentional theorem placeholders.
lake build Challenge
git diff --exit-code -- lean-toolchain lakefile.toml lake-manifest.json
