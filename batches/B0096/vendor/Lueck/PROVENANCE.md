# Provenance

Repository: https://github.com/anthropics/crypto-notes
Revision: a9d52cd52f439085d5bcb306a8c318cd258878e9, directory
notes/000195-lueck-approximation-fails/lean (library Lueck). Lean v4.34.1, Mathlib d13f23b7.
Licence: MIT or CC0 1.0 (LICENSE-MIT, LICENSE-CC0, copied unchanged from the repository root).

Shipped: only the 18 files of Lueck in the import closure of the modules of B0080, at their
upstream paths, unchanged except as listed below. The library requires the library Shared of the
same repository, shipped in ../Shared.

Changes:
- lakefile.toml is written for B0080: the library Lueck alone, the sibling package Shared required
  by path, Mathlib pinned to fc4f59e5, linter warnings switched off.
- Every file is converted to a Lean module: the line module is added before the imports, import
  becomes public import, and @[expose] public section follows the imports. The first line of each
  file says so. Statements are unchanged.
- The files below also have proofs adjusted for Lean v4.36.0 and Mathlib fc4f59e5 and say so on
  their first line:
  - Lueck/FewSolutions.lean: the instance argument of Subgroup.Normal.conj_mem is given as
    (H := S.K j) in place of inferInstance.
  - Lueck/Groups/Congruence.lean: in the definition term, coeff · k is written as the lambda
    fun q : S.F[X] => q.coeff k.
