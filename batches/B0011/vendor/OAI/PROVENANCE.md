# Provenance

Repository: https://github.com/openai/math
Revision: d8a83e95f2784780115951f4e26343f0de305676, directory lean/OAI/Computability/VPVNP.
Lean v4.34.1, Mathlib d13f23b7.
Licence: Apache License, Version 2.0 (LICENSE, copied unchanged from the repository).

Shipped: only the 143 files of that directory in the import closure of the modules of B0011, at
their upstream paths, unchanged except as listed below.

Changes:
- Every file is converted to a Lean module: two lines of notice and the line module are added
  before the imports, import becomes public import, and @[expose] public section follows the
  imports. Statements and proofs are otherwise unchanged.
- The library is compiled with backward.privateInPublic set (lakefile.toml of B0011), because
  some files use private declarations in public signatures; linter warnings are switched off.
- Three files are adapted to Lean v4.36.0 and Mathlib fc4f59e5, statements unchanged:
  - Barycenter.lean: public import Mathlib.Algebra.BigOperators.Ring.Finset added (Finset.mul_sum
    is no longer imported transitively).
  - SpanningStar.lean: public import Mathlib.Algebra.BigOperators.Field added (Finset.sum_div).
  - SpectralLocalizationCone.lean: the carrier of orderCone is written {x | FractionPositive f x}
    in place of FractionPositive f, since Mathlib now expects a set there.
