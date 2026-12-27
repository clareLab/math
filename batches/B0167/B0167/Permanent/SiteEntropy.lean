module

public import B0167.Permanent.RowEntropy
public import B0167.Permanent.Conditioning

@[expose] public section

namespace B0167

theorem site_entropy_colouring : SiteEntropyColouring :=
  site_entropy_colouring_of_rowEntropy row_entropy_permanent

end B0167
