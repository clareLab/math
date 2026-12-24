module

public import B0101.CompositeWeights
public import B0101.Necessity
public import B0101.Statements.Main

public section

namespace B0101

theorem R0234 : Statements.ProgressionReproduction :=
  progression_reproduction

theorem R0235 : Statements.CertificateModuli :=
  certificate_moduli

theorem R0236 : Statements.LandauProblems :=
  landau_problems

theorem R0237 : Statements.CompositeReproducingWeights :=
  composite_reproducing_weights

#print axioms R0234
#print axioms R0235
#print axioms R0236
#print axioms R0237

end B0101
