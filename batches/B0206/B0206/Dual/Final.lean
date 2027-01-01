module

public import B0206.Statements.Auxiliary
public import B0206.Dual.BlockVariationBounds

@[expose] public section

namespace B0206.Dual

open B0206

theorem forestDualityAndVariation : Auxiliary.DualFinal := fun hK hCD hEll hGM hW hFCN =>
  ⟨forestDuality hCD hFCN, blockVariationBounds hK hEll hGM hW hFCN, dualCoupleNorms⟩

end B0206.Dual
