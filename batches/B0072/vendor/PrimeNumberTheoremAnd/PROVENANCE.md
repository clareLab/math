# Provenance

Repository: https://github.com/FireflySentinel/selberg-class-counterexamples
Revision: 0a819232e84c0cb302ac8f26cf301112ae8d0836 (2026-12-22), directory
lean/vendor/PrimeNumberTheoremAnd, itself adapted from
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd at
127b50e33f6033e2147921167a117af96d9ba4ea (see ATTRIBUTION.md). Lean v4.35.0, Mathlib 56a00585.
Licence: Apache License, Version 2.0 (LICENSE); notices in NOTICE and ATTRIBUTION.md, copied
unchanged.

Shipped: only the 61 files in the import closure of the modules of B0072, unchanged except as
listed below.

Changes: lakefile.toml pins Mathlib fc4f59e5 and switches linter warnings off; the files below
are ported from Lean v4.35.0 and Mathlib 56a00585 to Lean v4.36.0 and Mathlib fc4f59e5,
statements unchanged, and say so on their first line.

Changed files:
- PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean
- PrimeNumberTheoremAnd/MellinCalculus.lean
- PrimeNumberTheoremAnd/PerronFormula.lean

Changed to remove a warning, statements unchanged, saying so on its first line:
- PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean: in the proof of
  integral_const_div_re_add_self the two steps contrapose! hx are replaced by contrapose hx (the
  negation push of contrapose! made no progress there and gave a warning).
