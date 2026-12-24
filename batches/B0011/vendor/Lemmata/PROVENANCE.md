# Provenance

Repository: https://github.com/ZIB-IOL/lemmata
Revision: a2dd430f283febd755a6ee6932d0b0fdabfb330c, directory lean/Lemmata/FockCircuits (entry
crossing-decomposition, contributor Kirill Khoruzhii), with the compatibility patch
lemmata-lean4341.patch of openai/math at d8a83e95f2784780115951f4e26343f0de305676 (lean/patches,
Apache License 2.0, copied here unchanged) applied.
Licence: Creative Commons Attribution 4.0 International (LICENSE, the legal code of
https://creativecommons.org/licenses/by/4.0/); the patch is under the Apache License 2.0 (see
vendor/OAI/LICENSE).

Shipped: only the 31 files of that directory in the import closure of the modules of B0011, at
their upstream paths, as they are after the patch, unchanged except as listed below.

Changes, for Lean v4.36.0 and Mathlib fc4f59e5, statements unchanged; both files say so in two
lines of notice before the line module:
- FiniteIdentity.lean: the deprecated import Mathlib.Data.Sum.Order is replaced by
  Mathlib.Order.Sum.Order; Finsupp.single_apply is added to the simp set of inversePrefix_coeff.
- MatchingResidue.lean: Finsupp.single_apply is added to the simp set of poleSelector_monomial.
