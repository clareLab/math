module

public import B0199.Moment.Cube.Theorems
public import B0199.Moment.Cube.CubePhaseTheorem

public section

namespace B0199.Moment.Cube

theorem strictLabelInjective_of_conditions (hT : Local.TameGeneratorP) (hsecs :
    Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec)
    (hζ : Main.ZetaSpec) : StrictLabelInjective :=
  strictLabelInjective_of_tame hT hsecs hS hL (separatingSetSpec_of hcc hS hL hζ)

theorem liftLabelCount_of_conditions (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hloc : Arith.LocalCocycleFiniteness)
    (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) :
    LiftLabelCount :=
  liftLabelCount_of (strictLabelInjective_of_conditions hT hsecs hS hcc hL hζ)
    (strictLabelCount_of hT hS hL hloc (separatingSetSpec_of hcc hS hL hζ))

theorem strictLabelCount_of_conditions (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hloc : Arith.LocalCocycleFiniteness) (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec)
    (hζ : Main.ZetaSpec) : StrictLabelCount :=
  strictLabelCount_of hT hS hL hloc (separatingSetSpec_of hcc hS hL hζ)

theorem firstEligibleChoice_of_conditions (hT : Local.TameGeneratorP) (hsecs :
    Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hcc : Arith.CocycleCountP) (hcf : Arith.CharacterFibres)
    (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) (hF : Main.FormScaleSpec) :
    FirstEligibleChoice :=
  firstEligibleChoice_of hT hsecs hS hζ hcf hF hL (strictLabelInjective_of_conditions hT hsecs hS
      hcc hL hζ)

theorem specifiedFacts_of_conditions (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec)
    (hζ : Main.ZetaSpec) : SpecifiedFacts :=
  specifiedFacts_of_tame hT hsecs hS hL (separatingSetSpec_of hcc hS hL hζ)

theorem tableCount_of_conditions (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hloc : Arith.LocalCocycleFiniteness)
    (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) : TableCount :=
  tableCount_of hT hsecs hS hL hζ hloc (separatingSetSpec_of hcc hS hL hζ)

theorem separatingSetSpec_of_conditions (hcc : Arith.CocycleCountP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) : SeparatingSetSpec :=
  separatingSetSpec_of hcc hS hL hζ

theorem missingCornerClosureP_of_conditions (hT : Local.TameGeneratorP) (hsecs :
    Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hcc : Arith.CocycleCountP) (hcf : Arith.CharacterFibres)
    (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec) (hcols : Main.LowColumnsSpec)
    (hbox : Algebra.BoxDivisibilityCore) (hdef : Algebra.DefectDivisibility) :
    MissingCornerClosureP :=
  missingCornerConditional hT hsecs hS hcc hcf hL hζ hcols hbox hdef

theorem prefixControlP_of_conditions (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec)
    (hζ : Main.ZetaSpec) (hcols : Main.LowColumnsSpec) (hbox : Algebra.BoxDivisibilityCore)
    (hpu : Algebra.PrefixUniquenessAbstract) : PrefixControlP :=
  prefixControlConditional hT hsecs hS hcc hL hζ hcols hbox hpu

theorem tableDecidesCounts_of_conditions (hT : Local.TameGeneratorP) (hsecs :
    Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hL : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hcols : Main.LowColumnsSpec) (hcf : Arith.CharacterFibres) : TableDecidesCounts :=
  tableDecidesCounts_of_column hT hsecs hS hL hζ hcols hcf

theorem cubePhaseP_of_conditions (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hcc : Arith.CocycleCountP) (hL : Main.LowLatticesSpec)
    (hζ : Main.ZetaSpec) (hcols : Main.LowColumnsSpec) (hbox : Algebra.BoxDivisibilityCore)
    (hdef : Algebra.DefectDivisibility) (hpu : Algebra.PrefixUniquenessAbstract)
    (hOC : Algebra.OperatorCoefficients) (hBC : Algebra.BooleanCoefficients)
    (hBR : Algebra.BooleanExpansion) (hCI : Algebra.CochainIdentity)
    (hAP : Local.AdmissiblePhaseP) (hLE : Local.LocalEntriesControlP) : CubePhaseP :=
  cubePhaseConditional hT hsecs hS hcc hL hζ hcols hbox hdef hpu hOC hBC hBR hCI hAP hLE

end B0199.Moment.Cube
