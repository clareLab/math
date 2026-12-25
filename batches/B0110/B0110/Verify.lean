module

public import B0110.GenericCommutator
public import B0110.MixedStates
public import B0110.RenyiMixed
public import B0110.SimultaneousSmoothing
public import B0110.Statements.Main

public section

namespace B0110

theorem R0254 : Statements.GenericModularCommutator :=
  generic_modular_commutator

theorem R0255 : Statements.MixedSmoothingFails :=
  mixed_smoothing_fails

theorem R0256 : Statements.RenyiSmoothingFails :=
  renyi_smoothing_fails

theorem R0257 : Statements.OneShotSmoothingFails :=
  simultaneous_smoothing_fails

#print axioms R0254
#print axioms R0255
#print axioms R0256
#print axioms R0257

end B0110
