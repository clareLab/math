module

public import B0138.Main.BiasProducts
public import B0138.Main.QuarticGowers
public import B0138.Rank.QuarticLinear
public import B0138.Statements.Main
public import B0105.Multilinear.PartitionRank

public section

namespace B0138

theorem R0334 : Statements.BiasSymmetrisedProducts :=
  biasSymmetrisedProducts B0105.polynomialPartitionRankBound

theorem R0335 : Statements.QuarticGowersRankBound :=
  quarticGowersRankBound (quarticGowersBound quarticLinearRankBound)

#print axioms R0334
#print axioms R0335

end B0138
