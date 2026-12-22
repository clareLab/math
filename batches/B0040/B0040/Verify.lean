module

public import B0040.Main
public import B0040.Statements.Main

public section

namespace B0040

theorem R0091 : Statements.ReductionModP :=
  reduction_mod_p

theorem R0092 : Statements.ReductionLinM :=
  reduction_lin_m

theorem R0093 : Statements.SeparatingSystems :=
  separating_systems

#print axioms R0091
#print axioms R0092
#print axioms R0093

end B0040
