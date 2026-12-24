module

public import B0105.Gowers.RankBound
public import B0105.Gowers.PhaseInverse

@[expose] public section

namespace B0105

theorem gowersNormRankBound : Statements.GowersNormRankBound :=
  gowersNormRankBound_of_polynomialPartitionRankBound polynomialPartitionRankBound

theorem polynomialPhaseInverse : Statements.PolynomialPhaseInverse :=
  polynomialPhaseInverse_of_gowersNormRankBound gowersNormRankBound

end B0105
