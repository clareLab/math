module

public import B0199.Moment.Cube.LabelConditions
public import B0199.Moment.Cube.FirstEligibleChoice
public import B0199.Moment.Cube.PrefixControl
public import B0199.Moment.Cube.TableCount
public import B0199.Moment.Cube.LiftLabels
public import B0199.Moment.Cube.MissingCorner
public import B0199.Moment.Cube.CornerConditions

public section

namespace B0199.Moment.Cube

theorem strictLabelFactsConditional : StrictLabelFactsConditional := by
  intro hT hsecs hS hloc hcc hcf hL hζ hcols hF
  have hsep := separatingSetSpec_of hcc hS hL hζ
  have hinj := strictLabelInjective_of_tame hT hsecs hS hL hsep
  have hcount := strictLabelCount_of hT hS hL hloc hsep
  exact ⟨hinj, tableDecidesCounts_of_column hT hsecs hS hL hζ hcols hcf,
    liftLabelCount_of hinj hcount, hcount, firstEligibleChoice_of hT hsecs hS hζ hcf hF hL hinj,
    specifiedFacts_of_tame hT hsecs hS hL hsep, tableCount_of hT hsecs hS hL hζ hloc hsep⟩

theorem separatingSetSpecConditional : SeparatingSetSpecConditional := separatingSetSpec_of

theorem prefixControlConditional : PrefixControlConditional :=
  fun hT hsecs hS hcc hL hζ hcols hbox hpu =>
    prefixControlP_of hT hsecs hS hL hζ hcols (separatingSetSpec_of hcc hS hL hζ) hbox hpu

theorem missingCornerConditional : MissingCornerConditional :=
  fun hT hsecs hS hcc hcf hL hζ hcols hbox hdef =>
    missingCornerClosureP_of hT hsecs hS hL hζ hcols hcf (separatingSetSpec_of hcc hS hL hζ) hbox
      hdef

end B0199.Moment.Cube
