# Provenance

Repository: https://github.com/anthropics/crypto-notes
Revision: a9d52cd52f439085d5bcb306a8c318cd258878e9, directory
notes/000017-index-of-encryption-and-complexity-notes/lean/shared (library Shared of the Lake
package of that note). Lean v4.34.1, Mathlib d13f23b7.
Licence: MIT or CC0 1.0 (LICENSE-MIT, LICENSE-CC0, copied unchanged from the repository root).

Shipped: only the 26 files of Shared in the import closure of the modules of B0080, at their
upstream paths, unchanged except as listed below.

Changes:
- lakefile.toml is written for B0080: the library Shared alone, Mathlib pinned to fc4f59e5, linter
  warnings switched off.
- Every file is converted to a Lean module: the line module is added before the imports, import
  becomes public import, and @[expose] public section follows the imports. The first line of each
  file says so. Statements are unchanged.
- The files below also have proofs or declarations adjusted for Lean v4.36.0 and Mathlib fc4f59e5
  (mostly the changed form of polynomial coefficients) and say so on their first line:
  - Shared/Algebra/Codes/Bivariate.lean: coeff_smul replaced by AddMonoidAlgebra.coeff_smul_apply,
    Finsupp.single_apply added to a simp set.
  - Shared/Algebra/Fields/Basic.lean: X_pow_card_sub_X_natDegree_eq replaced by
    natDegree_X_pow_sub_X.
  - Shared/Algebra/Fields/Trace.lean: Finsupp.single_apply added to a simp set; coeff · k written
    as a lambda.
  - Shared/Algebra/Groups/Index.lean: the theorem relIndex_mul_card renamed relIndex_mul_card_of_le
    and the theorems index_pos and index_inf removed, since Mathlib now declares these names in
    the namespace Subgroup; the one use of relIndex_mul_card follows the new name.
  - Shared/Algebra/MvPolynomial/SchwartzZippel.lean: Finsupp.single_apply added to a simp set;
    Polynomial.coeff · k written as a lambda.
  - Shared/Algebra/Polynomial/Lagrange.lean: Finsupp.single_apply added to a simp set; two steps
    use if_neg and simp in place of ite_eq_right and ite_eq_left; coeff · k written as a lambda.
