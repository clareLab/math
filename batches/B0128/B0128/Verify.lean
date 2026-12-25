module

public import B0128.Cayley.Main
public import B0128.Main.Explicit
public import B0128.Main.Optimal
public import B0128.Statements.Main

public section

universe u

namespace B0128

theorem R0309 : Statements.CertificateRateLogarithmicBounds.{u} :=
  certificate_rate_logarithmic_bounds

theorem R0310 : Statements.CayleyTranslationLogarithmicGap.{u} :=
  cayley_translation_certificate_gap

theorem R0311 : Statements.LogarithmicCertificateSeparationExplicit.{u} :=
  logarithmic_certificate_gap_explicit

theorem R0312 : Statements.DistortionLowerBoundExplicit.{u} :=
  distortion_lower_bound_explicit

#print axioms R0309
#print axioms R0310
#print axioms R0311
#print axioms R0312

end B0128
