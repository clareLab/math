# Provenance

Repository: https://github.com/FireflySentinel/selberg-class-counterexamples
Revision: 0a819232e84c0cb302ac8f26cf301112ae8d0836 (2026-12-22), directory lean. Lean v4.35.0,
Mathlib 56a00585.
Licence: Apache License, Version 2.0 (LICENSE, copied from the repository root); README.md is
copied from the repository root.

Shipped: only the 80 files of SelbergDefinitions and SelbergOrthogonality in the import closure
of the modules of B0123, unchanged. None of them imports the vendored subset of abc-lean in
lean/vendor/Arithmetic, which is not shipped.

Changes:
- lakefile.toml: the sibling package PrimeNumberTheoremAnd is required by path, Mathlib fc4f59e5
  is pinned, the library SelbergChallenge is not declared, linter warnings are switched off.
