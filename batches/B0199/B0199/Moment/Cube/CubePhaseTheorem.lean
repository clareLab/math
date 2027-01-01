module

public import B0199.Moment.Cube.CubePhase
public import B0199.Moment.Cube.Theorems
public import B0199.Moment.Cube.PhaseConditions

public section

namespace B0199.Moment.Cube

theorem cubePhaseConditional : CubePhaseConditional :=
  fun hT hsecs hS hcc hL hζ hcols hbox hdef hpu hOC hBC hBR hCI hAP hLE =>
    cubePhaseP_of hT hsecs hS hL hζ hcols (separatingSetSpec_of hcc hS hL hζ)
      (prefixControlConditional hT hsecs hS hcc hL hζ hcols hbox hpu) hbox hdef hpu hOC hBC hBR hCI
      hAP hLE

end B0199.Moment.Cube
