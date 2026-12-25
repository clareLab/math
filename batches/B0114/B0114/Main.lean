module

public import B0114.Chain.CompleteFlag
public import B0114.Flag.ChainRank
public import B0114.Gaussian.CentralRange
public import B0114.InnerProduct.BelowTheta
public import B0114.InnerProduct.CapacityBound
public import B0114.InnerProduct.LovaszNumber
public import B0114.Polynomial.AverageRank
public import B0114.SignMatrix.Main
public import B0114.Statements.Main

public section

namespace B0114

theorem conflictGraph_rank : Statements.SignMatrixConflictRank :=
  fun F _ R S _ _ _ _ D =>
    ⟨fun K _ _ lab M hunit hsupp => signMatrixConflictRank F R S D K lab M hunit hsupp,
      conflictGraphMinrank F R S D⟩

theorem innerProductConflictGraph_bounds : Statements.InnerProductConflictGraph := by
  intro h hh F _ _
  obtain ⟨h1, h2, h3⟩ := innerProductCapacityBound h hh F
  obtain ⟨h4, -, -, h5⟩ := innerProduct_indepNum_lovaszTheta_bounds h hh
  exact ⟨h1, h2, h3, h4, h5, fun h8 => h2.trans_lt ((innerProductBelowTheta h h8).trans_le h5)⟩

theorem flagChain_rank : Statements.FlagChainRank :=
  ⟨flagChainRank, completeFlagProbability, centralRangeProbability⟩

theorem affine_average_rank : Statements.AffineAverageRank :=
  fun F _ _ _ => ⟨affineAverageRank F, fun k L _ => linearSpaceAverageRank.1 F k L,
    linearSpaceAverageRank.2 F⟩

end B0114
