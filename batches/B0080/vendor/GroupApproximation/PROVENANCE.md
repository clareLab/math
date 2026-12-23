# Provenance

Repository: https://github.com/peterburton1728/hyperlinear-not-sofic
Revision: 5aab82506f6a044e7034a625f7701a721e1283b5, directory lean/GroupApproximation, itself
taken from https://github.com/SauersML/group-approximation at
b4cbab68177c23556f0db49f8a45a431729f6e23. Lean v4.35.0, Mathlib 56a00585.
Licence: Apache License, Version 2.0 (LICENSE, copied unchanged from lean/LICENSE); attribution
notices in NOTICE.

That directory converted the upstream files to Lean modules with compatibility edits for Lean
v4.35.0; every file begins with a notice saying so. provenance/ is copied unchanged from
lean/provenance of that repository (README.md, group-approximation-manifest.json,
group-approximation.patch, compatibility-edits.patch) and records those changes for all 120
files of that directory.

Shipped: only the 57 files in the import closure of the modules of B0080, unchanged except as
listed below.

Changes: lakefile.toml is written for B0080 (library GroupApproximation, Mathlib pinned by commit,
linter warnings switched off). The three files below are adapted to Lean v4.36.0 and Mathlib
fc4f59e5, statements unchanged, and say so on their first line:

- GroupApproximation/Leavitt/ElementaryGroup.lean: two proofs of finite generation close with
  inferInstance in place of Group.closure_finset_fg, which Mathlib no longer has.
- GroupApproximation/Leavitt/UniversalLeavittOver.lean: the equivalence FreeMonoid.ofList is
  replaced by FreeMonoid.toListEquiv.symm.
- GroupApproximation/PropertyT/FreeAlgebraDegree.lean: the same replacement, two simp lemmas
  relating the two equivalences, and one proof step rewritten.
