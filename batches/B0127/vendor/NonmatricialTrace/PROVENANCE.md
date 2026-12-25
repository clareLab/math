# Provenance

Repository: https://github.com/levene-math/connes-embedding-lean
Revision: b1c4f74.
Licence: Apache License 2.0 (NonmatricialTrace/LICENSE).

Shipped: the library NonmatricialTrace, the 13 Lean files in the import closure of the modules of
B0127, at their upstream paths, unchanged except as listed below.

Changes:
- lakefile.toml is written for B0127: Mathlib pinned to fc4f59e5, sibling packages required by path,
  linter warnings switched off.
- The files below have compatibility edits for Lean v4.36.0 and Mathlib fc4f59e5 (see ../../NOTICE) and
  say so on their first line:
  - NonmatricialTrace/Tracial/Realization.lean
  - NonmatricialTrace/Tracial/SyncSeparation.lean
