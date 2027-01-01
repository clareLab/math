module

public import B0198.RamifiedCharacters.Core.FirstMomentInputs
public import B0198.RamifiedCharacters.Core.LocalColumnLaws
public import B0198.Arithmetic.DiscriminantBound
public import B0198.Moment.Arith.Final
public import B0198.Moment.Arith.LocalSquareClasses
public import B0198.Moment.Local.Final
public import B0198.Moment.Cube.Final
public import B0198.Moment.Means.Final
public import B0198.Moment.Means.PhaseSums

public section

namespace B0198.Moment

theorem sectionFamilies : Local.SectionFamilies :=
  Local.sectionFamilies Arith.isEnlargedAll

theorem rowCharacters : Means.RowCharacters :=
  Means.rowCharacters Local.binaryCupReciprocity Local.tameCupError sectionFamilies
    Arith.isEnlargedAll

theorem firstMomentBoundsPaired : Main.FirstMomentBoundsPaired :=
  firstMomentBoundsPaired_of_parts B0198.Arithmetic.finiteDiscriminantSublevels
    Arith.supportMoments Arith.frobeniusDetection Arith.sampleDensity Local.binaryCupReciprocity
    sectionFamilies Arith.galoisRectangleDyadic rowCharacters Arith.isEnlargedAll

theorem cubePhase : Cube.CubePhase :=
  Cube.cubePhase Local.tameGeneratorVanishing Arith.isEnlargedAll sectionFamilies
    (Local.constantLocalEntryAtLevel local_column_laws)
    (Local.unramifiedLocalEntryAtLevel local_column_laws)
    (Local.prefixPlaceEntryFrobenius local_column_laws)
    (Local.endpointEntryFrobenius local_column_laws)

theorem phaseSumsPaired : Means.PhaseSumsPaired :=
  Means.phaseSumsPaired B0198.Arithmetic.finiteDiscriminantSublevels
    Arith.galoisRectangleDyadic Arith.gridDecompositionAll Arith.supportMoments
    Arith.isEnlargedAll Local.tameGeneratorVanishing Arith.prefixFieldBounds
    (Cube.strictLabelFactsSplit Local.tameGeneratorVanishing Arith.isEnlargedAll sectionFamilies)
    (Cube.missingCornerClosure Local.tameGeneratorVanishing Arith.isEnlargedAll
      sectionFamilies)
    (Cube.prefixCocycleOfLiftsFixed Local.tameGeneratorVanishing Arith.isEnlargedAll
      sectionFamilies)
    cubePhase firstMomentBoundsPaired Arith.interiorEndpointMass sectionFamilies
    Arith.sampleDensity Arith.localClassFromCharacters

end B0198.Moment
