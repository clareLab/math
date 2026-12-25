# Provenance

Repository: https://github.com/leanprover-community/mathlib4
Revision: c55e6e786f49471c72fbddbec5415808896aec1e, file Mathlib/Probability/Distributions/Uniform.lean.
Licence: Apache License 2.0 (ProbabilityMassFunction/LICENSE).

Shipped: ProbabilityMassFunction/Uniform.lean, the uniform probability mass functions of that file.

Changes:
- PMF.uniformOfFinset is renamed PMF.uniformOn and PMF.uniformOfFintype is renamed PMF.uniform
  (Mathlib fc4f59e replaced these definitions by measures and uses the old names for deprecated
  aliases of those); the first line of the file says so. Statements are otherwise unchanged.
- lakefile.toml is written for B0127: Mathlib pinned to fc4f59e5, linter warnings switched off.
