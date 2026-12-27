module

public import B0156.Elementary.ProductBelow
public import B0156.Reduction.WeightedSparsification
public import B0156.Sampling.PositiveDefinite
public import B0156.Structure.Range

public section

namespace B0156

theorem sparsifierSizeClassification : Statements.SparsifierSizeClassification := by
  unfold Statements.SparsifierSizeClassification
  exact ⟨twoQubitRangeClassification, positiveDefiniteUpperBound, positiveDefiniteAboveThreshold,
    positiveDefiniteBelowThreshold, productAboveThreshold, productBelowThreshold,
    entangledRangeSparsification⟩

end B0156
