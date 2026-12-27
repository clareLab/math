module

public import B0165.Geometry.LargerDegree
public import B0165.Ingleton.ConstantError
public import B0165.Shape.Entanglement
public import B0165.Shape.UnbalancedExpander
public import B0165.Statements.Main

public section

namespace B0165

theorem R0409 : SpectralIngletonConstantError :=
  spectral_ingleton_constant_error

theorem R0410 : LargerDegreeIngletonFails :=
  larger_degree_ingleton_fails

theorem R0411 : SpectralEntanglementBound :=
  spectral_entanglement_bound

theorem R0412 : UnbalancedExpanderShapeGap :=
  unbalanced_expander_shape_gap

#print axioms R0409
#print axioms R0410
#print axioms R0411
#print axioms R0412

end B0165
