module

public import B0167.Main
public import B0167.Statements.Main

public section

namespace B0167

theorem R0417 : Statements.InterchangeVersusOneParticle :=
  interchange_versus_one_particle

theorem R0418 : Statements.BoundedFieldTruncatedProfile :=
  bounded_field_truncated_profile

theorem R0419 : Statements.MarginalEntropyPermanentColouring :=
  ⟨row_entropy_permanent, site_entropy_colouring⟩

theorem R0420 : Statements.HypergraphShuffleGap :=
  hypergraph_shuffle_gap

#print axioms R0417
#print axioms R0418
#print axioms R0419
#print axioms R0420

end B0167
