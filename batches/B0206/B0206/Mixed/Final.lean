module

public import B0206.Mixed.Theorem

@[expose] public section

namespace B0206.Mixed

theorem forestInterpolationBounds : Auxiliary.MixedFinal :=
  fun hW hC hF hP hD hB hDN hPerm hE => forest_interpolation hW hC hF hP hD hB hDN hPerm hE

end B0206.Mixed
