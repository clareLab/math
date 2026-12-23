module

public import B0080.Cayley.Main
public import B0080.Embedding.Main
public import B0080.Rank.ChainDependence
public import B0080.Statements.Main

public section

namespace B0080

theorem R0179 : Statements.KazhdanEmbedding :=
  kazhdan_embedding

theorem R0180 : Statements.RankDependsOnChain :=
  rank_depends_on_chain

theorem R0181 : Statements.CayleyRankDependence :=
  cayley_rank_dependence

#print axioms R0179
#print axioms R0180
#print axioms R0181

end B0080
