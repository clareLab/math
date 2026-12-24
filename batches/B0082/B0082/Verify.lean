module

public import B0082.Main.Separation
public import B0082.Main.Distortion
public import B0082.Statements.Main

public section

universe u

namespace B0082

theorem R0184 : Statements.CertificateWeightedGirthBound.{u} :=
  certificate_weighted_girth_bound

theorem R0185 : Statements.LogarithmicCertificateSeparation.{u} :=
  logarithmic_certificate_separation

theorem R0186 : Statements.DistortionLowerBound.{u} :=
  distortion_lower_bound

#print axioms R0184
#print axioms R0185
#print axioms R0186

end B0082
