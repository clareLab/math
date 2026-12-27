module

public import B0142.Detection.Bifurcation
public import B0142.Detection.Explicit
public import B0142.Detection.LowerBound
public import B0142.Detection.Minimisation
public import B0142.Detection.Numerics
public import B0142.Detection.Outside
public import B0142.Model.Product

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set

theorem detection_classification_of_gt_positiveRoot
    (hgt : ∀ a b h c D : ℝ, 0 < a → 0 < b → |h| < b →
      2 * normalCDF a - 1 ≤ normalCDF (c - h + b) - normalCDF (c - h - b) →
      positiveRoot b h < c →
      cdfDifference b h c - cdfDifference b h (negativeRoot b h) ≤ D →
      minimalMixtureDistance a ≤ D) :
    Statements.DetectionClassification := by
  refine ⟨?_, exists_uniform_label_gaussian, ?_, existsUnique_logCosh_root, fun z hz hroot ↦ ?_⟩
  · intro d Ω _ P _ B X G a hB hX hG h0 hGlaw hind ha hTV
    exact detection_lower_bound_of_outside (two_point_outside_of_gt_positiveRoot hgt) hB hX hG h0
      hGlaw hind ha hTV
  · intro a h Ω _ P _ B G hB hG h0 hGlaw hind ha
    exact explicit_model a h hB hG h0 hGlaw hind ha
  · obtain ⟨n1, n2, n3, n4⟩ := logCosh_root_numerics hz hroot
    exact ⟨n1, n2, n3, n4, detection_minimiser hz hroot⟩

theorem detection_classification : Statements.DetectionClassification :=
  detection_classification_of_gt_positiveRoot fun _ _ _ _ _ ha hb hh he hc hW ↦
    two_point_of_gt_positiveRoot ha hb hh he hc hW

end B0142
