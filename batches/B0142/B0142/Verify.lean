module

public import B0142.Detection.Classification
public import B0142.Information.LabelInformation
public import B0142.Posterior.NearAffine
public import B0142.Recovery.TotalVariation
public import B0142.Sharp.Bound
public import B0142.Statements.Main

public section

namespace B0142

theorem R0346 : Statements.RecoveryTotalVariation :=
  recovery_total_variation

theorem R0347 : Statements.SharpRecoveryBound :=
  sharp_recovery_bound

theorem R0348 : Statements.LabelInformation :=
  label_information

theorem R0349 : Statements.DetectionClassification :=
  detection_classification

theorem R0350 : Statements.NearAffinePosteriorMean :=
  near_affine_posterior_mean

#print axioms R0346
#print axioms R0347
#print axioms R0348
#print axioms R0349
#print axioms R0350

end B0142
