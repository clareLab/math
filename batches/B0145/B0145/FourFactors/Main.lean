module

public import B0145.FourFactors.Assembly
public import B0145.FourFactors.CertificateCheck
public import B0145.FourFactors.FanoCase

@[expose] public section

namespace B0145.FourFactors

open Statements

theorem fourFactorThresholds_of_fanoMixed (hF : FanoMixed) : FourFactorThresholds :=
  fourFactorThresholds_of certificateValid hF

theorem fourFactorThresholds : FourFactorThresholds :=
  fourFactorThresholds_of_fanoMixed fanoMixed

end B0145.FourFactors
