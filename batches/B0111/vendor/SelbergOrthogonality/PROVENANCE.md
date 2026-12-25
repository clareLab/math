# Provenance

Repository: https://github.com/FireflySentinel/selberg-class-counterexamples
Revision: 0a819232e84c0cb302ac8f26cf301112ae8d0836 (2026-12-22), directory lean. Lean v4.35.0,
Mathlib 56a00585.
Licence: Apache License, Version 2.0 (LICENSE, copied from the repository root); README.md is
copied from the repository root.

Shipped: only the 347 files of SelbergDefinitions and SelbergOrthogonality in the import closure
of the modules of B0111, unchanged except as listed below. The vendored subset of abc-lean in
lean/vendor/Arithmetic is replaced by the original abc-lean files (package Arithmetic); its
Lib/Compat layer supplied declarations of Mathlib fc4f59e5 and is not needed.

Changes:
- lakefile.toml: the sibling packages Arithmetic and PrimeNumberTheoremAnd are required by path,
  Mathlib fc4f59e5 is pinned, the library SelbergChallenge is not declared, linter warnings are
  switched off.
- The files below are ported from Lean v4.35.0 and Mathlib 56a00585 to Lean v4.36.0 and Mathlib
  fc4f59e5, statements unchanged, and say so on their first line. The file importing
  Theorems.Riemann (ShortPrimes/Main.lean) also imports Mathlib, which the replaced Lib/Compat
  layer imported.

Changed files:
- SelbergOrthogonality/ShortPrimes/Basic.lean
- SelbergOrthogonality/ShortPrimes/Main.lean
- SelbergOrthogonality/DensityUpper/DiscArea.lean (argument of circleAverage_log_norm)
- SelbergOrthogonality/Prescription/Data.lean (binder type of one lambda)
- SelbergOrthogonality/MainFinish/Signed.lean (binder type of one lambda)
