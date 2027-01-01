module

public import B0199.Moment.Means.PhaseSumsReduction
public import B0199.Moment.Means.FormScale
public import B0199.Moment.Means.EndpointMajorantProof
public import B0199.Moment.Means.LevelSumConditions
public import B0199.Moment.Means.RowCharacters
public import B0199.Moment.Means.UnramifiedCup

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Filter Topology

theorem phaseSumsConditional : PhaseSumsConditional := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 _ h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
    h25 h26 h27 h28 h29
  have hctl : EndpointControls := endpointControls_of h9 h10 h22 h7 h26 h14 h25 h16 h18 h8
    (endpointMajorant_of h4 h7 h8 h10 h14 h22 h25 h26 h27 h28)
  exact phaseSums_of_paddedMean h2 h3 h5 h6 h7 h9 h10 h14 h15 h16 h21 h22 h26 h27 h29
    (paddedMeanBound_of (colouredFactorisation_of h19 (residueFormAdditive_holds h26) hctl) h17)

end B0199.Moment.Means
