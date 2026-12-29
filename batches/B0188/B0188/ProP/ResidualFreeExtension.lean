module

public import B0188.ProP.FreeByPadicApproximation
public import B0188.ProP.CosetBasis

@[expose] public section

open B0176 B0183

namespace B0188

universe u v

theorem residualFreeByPadicRank : ResidualFreeByPadicRank.{u, v} := by
  intro p _ G _ _ _ _ _ hg _ hb k _ _
  exact integralApproximation_of_freeByPadic hg hb

end B0188
