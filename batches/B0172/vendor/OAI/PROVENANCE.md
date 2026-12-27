# Provenance

Repository: https://github.com/openai/math
Revision: 25d68c071b4859f800ddbe07a3d51f37830104d2,
directory lean/OAI/Probability/GaussianPropeller.
Shipped: the import closure of OAI.Probability.GaussianPropeller.FourCells (44 files; not shipped:
Configuration.lean, Elimination.lean, Main.lean), at their upstream paths below OAI/. Upstream
toolchain Lean v4.34.1, Mathlib d13f23b7.
Licence: Apache License 2.0 (LICENSE, copied unchanged from lean/LICENSE); attribution in NOTICE.

The files import only one another and Mathlib. The paths in the list below are relative to
OAI/Probability/GaussianPropeller/.

## Changes

Changes are listed below. Each modified Lean file carries a change notice.

1. Dual.lean replaces `MinimalOptimal` (an optimal partition with the least number of cells
   of positive measure) with `NondegenerateOptimal A`. This requires `Optimal A` and
   ⟪centroid (A i), centroid (A j)⟫ ≠ 0 for distinct i, j whose cells have positive measure.
   `negative_inner_of_minimal` now uses the second conjunct directly. The theorem
   `exists_minimal_optimal` is removed. The new hypothesis replaces `MinimalOptimal` in
   Dual.lean, SmallCell.lean, CapReduction.lean, SpanReduction.lean, FourReduction.lean,
   CellBounds.lean, ConeReduction.lean and ResidualBounds.lean. For optimal partitions of
   positive value, B0172/Propeller/Gram.lean proves strict negativity for such pairs in
   `inner_moment_neg_of_maximal`.
2. Eight lemmas weaken the hypothesis 9/(8π) < C (or < value A) to 9/(8π) ≤ C (or ≤ value A).
   They are `sqrt_threshold` and `minimal_cap_three` in SmallCell.lean, `sqrt_value_lower`,
   `normalize_pair_constant` and `minimal_normalized_pair` in SpanReduction.lean,
   `normalized_tuple_pair` in FourReduction.lean, and `minimal_loss_constraint` and
   `minimal_universal_loss` in CellBounds.lean. Both square-root bounds now conclude ≤.
   The proofs use non-strict inequalities where needed, including `sq_le_sq₀` and
   `.trans_le hC`. The lemma `minimal_linear_quadratic` keeps its strict bound and passes
   `hC.le` to `minimal_universal_loss`.
3. With Mathlib fc4f59e5 the proofs use ↔ for almost-everywhere equality of sets.
   Dual.lean (`active_eq_closedCell_ae`) and Attainment.lean (`closedCell_eq_scoreCell_ae`)
   drop `apply propext`. In Attainment.lean, `partition_congr_ae` changes the membership
   relation from = to ↔ and uses `.mp` and `.mpr` in place of `Eq.mp` and `Eq.mpr`.
4. In Dual.lean, `width_nonneg` gives the first `have` an explicit type.
5. OneCell.lean changes the order of the tactic alternatives in three proofs, using
   `solve | ring` first. ConeConcavity.lean makes two set integral arguments and a derivative
   composition explicit. HeatMaximum.lean specifies a membership hypothesis and simplifies
   a derivative composition explicitly. In QuantileCalculus.lean,
   `quantile_gradient_line_derivative` spells out a derivative argument and drops
   `<;> try rfl` after `convert hh using 1`.
6. CapBounds.lean expands the derivative argument in `capP_three_sphere`. CapNumeric.lean
   simplifies `id_eq` before two square-root derivative proofs. PairIntegral.lean uses a
   pointwise identity and `integral_congr_ae` in `integral_pos_cube_gaussian`. Scalar.lean
   supplies four explicit nonnegativity proofs for scalar multiplication. ConeReduction.lean
   and QuantileCalculus.lean set `maxHeartbeats` to 1000000 locally for `minimal_loss_upper`
   and `quantile_gradient_line_derivative`, respectively.
7. All 44 files use the Lean module system with public imports and exposed public sections.
   Model.lean imports individual Mathlib modules. Long lines are wrapped.

The batch supplies lakefile.toml for OAI, pins Mathlib to fc4f59e5, sets `autoImplicit` to
false and `maxHeartbeats` to 1000000, and disables selected linters. The upstream lakefile.lean,
manifest and other libraries are omitted. Only items 1 and 2 change mathematical statements.

Use: B0172/Propeller/Equality.lean applies `four_incompatibility` (FourCells.lean) and
`linear_quadratic_of_loss` (ProbabilityBounds.lean, with `minimal_universal_loss`) to optimal
partitions with all cells of positive measure and Σ|z_i|² ≥ 9/(8π); this gives the four-cell case
and the bound 0.415 r + 0.15 r² ≤ p in the proof of the propeller inequality with its equality
case (B0172/Propeller/Optimality.lean, `PropellerEquality`).
