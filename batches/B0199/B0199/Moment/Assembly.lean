module

public import B0199.Moment.Algebra.Theorems
public import B0199.Moment.Arith.Theorems
public import B0199.Moment.Local.Theorems
public import B0199.Moment.Means.Theorems
public import B0199.Moment.Main.Theorems
public import B0199.Moment.Cube.ConditionalTheorems

public section

namespace B0199.Moment.Assembly

open B0199.Moment

theorem tameGeneratorsExist : Local.TameGeneratorsExist :=
  Local.tameGeneratorsExist

theorem tameReciprocityAll : Local.TameReciprocityAll :=
  Local.tameReciprocityConditional Algebra.relationErrorTame

theorem cupReciprocityOdd : Local.CupReciprocityOdd :=
  Local.cupReciprocityConditional Algebra.relationErrorTame

theorem phaseOnLP (hB : B0199.Cyclic.BrauerInjectivityP) : Local.PhaseOnLP :=
  Local.phaseOnLPConditional hB Algebra.relationErrorTame

theorem levelColumnsP : Main.LevelColumnsP :=
  Main.levelColumnsOfTame tameGeneratorsExist

theorem sectionFamiliesP : Local.SectionFamiliesP :=
  Local.sectionFamiliesConditional Arith.enlargedSetSpec tameReciprocityAll

theorem admissiblePhaseP : Local.AdmissiblePhaseP :=
  Local.admissiblePhaseConditional levelColumnsP Local.lamRelativePhase Algebra.levelPairingLaws
      Algebra.operatorCoefficients

theorem localEntriesControlP : Local.LocalEntriesControlP :=
  Local.localEntriesControlConditional levelColumnsP Arith.enlargedSetSpec
      Algebra.operatorCoefficients Algebra.levelPairingLaws Algebra.affineLinearization
    Algebra.localTameCondition Algebra.endpointLocalValues Algebra.booleanExpansion
        Algebra.replacementOdd Algebra.booleanCoefficients Algebra.cochainIdentity
    Algebra.mergingRules Algebra.relationErrorTame

theorem strictLabelFactsP : Cube.StrictLabelFactsP :=
  Cube.strictLabelFactsConditional Local.tameGeneratorP sectionFamiliesP Arith.enlargedSetSpec
      Arith.localCocycleFiniteness Arith.cocycleCountP Arith.characterFibres
    B0199.Moment.lowLattices_spec B0199.Moment.zetaL_spec Main.lowColumnsSpec Main.formScaleSpec

theorem separatingSetSpec : Cube.SeparatingSetSpec :=
  Cube.separatingSetSpecConditional Arith.cocycleCountP Arith.enlargedSetSpec
      B0199.Moment.lowLattices_spec
      B0199.Moment.zetaL_spec

theorem prefixControlP : Cube.PrefixControlP :=
  Cube.prefixControlConditional Local.tameGeneratorP sectionFamiliesP Arith.enlargedSetSpec
      Arith.cocycleCountP B0199.Moment.lowLattices_spec B0199.Moment.zetaL_spec
    Main.lowColumnsSpec Algebra.boxDivisibilityCore Algebra.prefixUniquenessAbstract

theorem missingCornerClosureP : Cube.MissingCornerClosureP :=
  Cube.missingCornerConditional Local.tameGeneratorP sectionFamiliesP Arith.enlargedSetSpec
      Arith.cocycleCountP Arith.characterFibres B0199.Moment.lowLattices_spec
    B0199.Moment.zetaL_spec Main.lowColumnsSpec Algebra.boxDivisibilityCore
        Algebra.defectDivisibility

theorem cubePhaseP : Cube.CubePhaseP :=
  Cube.cubePhaseConditional Local.tameGeneratorP sectionFamiliesP Arith.enlargedSetSpec
      Arith.cocycleCountP B0199.Moment.lowLattices_spec B0199.Moment.zetaL_spec
    Main.lowColumnsSpec Algebra.boxDivisibilityCore Algebra.defectDivisibility
        Algebra.prefixUniquenessAbstract Algebra.operatorCoefficients Algebra.booleanCoefficients
    Algebra.booleanExpansion Algebra.cochainIdentity admissiblePhaseP localEntriesControlP

theorem rowCharactersP : Means.RowCharactersP :=
  Means.rowCharactersConditional cupReciprocityOdd Local.tameCupErrorOdd Local.tameGeneratorP
      Means.unramifiedCupCoboundary sectionFamiliesP
    Arith.enlargedSetSpec B0199.Moment.zetaL_spec B0199.Moment.lowLattices_spec Main.lowColumnsSpec

theorem firstMomentBoundsP : Main.FirstMomentBoundsP :=
  Main.firstMomentConditional Arith.weightedSupportCounts Arith.characterFibres
      Arith.galoisRectangleP Arith.frobeniusDetectionP Arith.supportMoments Arith.gridDecomposition
    Arith.enlargedSetSpec Arith.selmerRankBound Arith.cocycleCountP Arith.localCocycleFiniteness
        Local.tameGeneratorP cupReciprocityOdd Local.tameCupErrorOdd
    sectionFamiliesP rowCharactersP Algebra.affineLinearization Algebra.localTameCondition
        Algebra.matchingOdd Algebra.operatorCoefficients

theorem phaseSumsP : Means.PhaseSumsP :=
  Means.phaseSumsConditional Arith.weightedSupportCounts Arith.characterFibres Arith.cocycleCountP
      Arith.galoisRectangleP Arith.supportMoments Arith.gridDecomposition
    Arith.enlargedSetSpec Arith.prefixFieldBoundsP Arith.localCocycleFiniteness Local.tameGeneratorP
        cupReciprocityOdd Local.tameCupErrorOdd Means.unramifiedCupCoboundary
    sectionFamiliesP strictLabelFactsP separatingSetSpec missingCornerClosureP
    prefixControlP cubePhaseP levelColumnsP firstMomentBoundsP B0199.Moment.zetaL_spec
        B0199.Moment.rootSystemP_spec
    B0199.Moment.muLog_spec B0199.Moment.uniformiserAt_spec B0199.Moment.lowLattices_spec
        Main.lowColumnsSpec
        Algebra.separatingElement Algebra.powerTruncation

end B0199.Moment.Assembly
