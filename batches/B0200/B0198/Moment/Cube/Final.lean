module

public import B0198.Moment.Cube.PrefixUniqueness
public import B0198.Moment.Cube.StrictLabels
public import B0198.Moment.Cube.LiftLabels
public import B0198.Moment.Cube.SeparatingSet
public import B0198.Moment.Cube.LabelCount
public import B0198.Moment.Cube.ActivePositions
public import B0198.Moment.Cube.TableData
public import B0198.Moment.Cube.ActivePositionExistence
public import B0198.Moment.Cube.MixedDifferences
public import B0198.Moment.Cube.FourierSums
public import B0198.Moment.Cube.PrefixExistence
public import B0198.Moment.Cube.UnramifiedLocal
public import B0198.Moment.Cube.CubeFaces
public import B0198.Moment.Cube.CornerClosure
public import B0198.Moment.Cube.TableRigidity
public import B0198.Moment.Cube.FixedPlaceTable
public import B0198.Moment.Cube.FixedCornerClosure
public import B0198.Moment.Cube.FixedPrefix
public import B0198.Moment.Cube.CountTransfer
public import B0198.Moment.Arith.Conditions
public import B0198.Moment.Cube.PhaseSum
public import B0198.Moment.Cube.CornerPairing
public import B0198.Moment.Cube.CubePhaseProof

public section

namespace B0198.Moment.Cube

theorem prefixCocycleUniqueness : PrefixCocycleUniqueness := prefix_cocycle_uniqueness

theorem separatingSetSeparates (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) : SeparatingSetSeparates :=
  fun D d Z => isSeparating_separatingSet hTame (hbig D) d Z

theorem representativesDetermined (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    RepresentativesDetermined :=
  representativesDetermined_of hbig (fun D d => Classical.epsilon_spec (hsec D d))
    (separatingSetSeparates hTame hbig)

theorem strictLabelInjective (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    StrictLabelInjective :=
  strictLabelInjective_of (representativesDetermined hTame hbig hsec)

theorem specifiedChoice (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    SpecifiedChoice :=
  specifiedChoice_of (strictLabelInjective hTame hbig hsec)

theorem liftLabelCount (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    LiftLabelCount :=
  liftLabelCount_of (representativesDetermined hTame hbig hsec)
    (strictLabelInjective hTame hbig hsec)

theorem strictLabelCount (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    StrictLabelCount :=
  strictLabelCount_of (representativesDetermined hTame hbig hsec)
    (fun D d Z => separatingSet_card_le hTame (hbig D) d Z)

theorem activePositionUniqueness (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) : ActivePositionUniqueness :=
  activePositionUniqueness_of hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem tableDecidesLocalData (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) : TableDecidesLocalData :=
  tableDecidesLocalData_of hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem activePositionChoice (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) : ActivePositionChoice :=
  activePositionChoice_of hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem prefixCocycleOfLifts (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    PrefixCocycleOfLifts :=
  prefixCocycleOfLifts_of hTame hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem tableDecidesCounts (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) : TableDecidesCounts :=
  tableDecidesCounts_of hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem tableDecidesLocalDataFixed (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) : TableDecidesLocalDataFixed :=
  tableDecidesLocalDataFixed_of hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem specifiedChoiceFixed (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    SpecifiedChoiceFixed :=
  specifiedChoiceFixed_of (strictLabelInjective hTame hbig hsec)

theorem missingCornerClosure (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    MissingCornerClosure :=
  missingCornerClosure_of hTame hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem prefixCocycleOfLiftsFixed (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    PrefixCocycleOfLiftsFixed :=
  prefixCocycleOfLiftsFixed_of hTame hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem tableDecidesCountsSplit (hbig : B0198.Moment.Arith.IsEnlargedAll)
    (hsec : B0198.Moment.Local.SectionFamilies) : TableDecidesCountsSplit :=
  tableDecidesCountsSplit_of hbig (fun D d => Classical.epsilon_spec (hsec D d))

theorem strictLabelFactsSplit (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies) :
    StrictLabelFactsSplit :=
  ⟨strictLabelInjective hTame hbig hsec, tableDecidesCountsSplit hbig hsec,
    liftLabelCount hTame hbig hsec, strictLabelCount hTame hbig hsec,
    activePositionChoice hbig hsec, specifiedChoiceFixed hTame hbig hsec⟩

theorem cubePhase (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : B0198.Moment.Arith.IsEnlargedAll) (hsec : B0198.Moment.Local.SectionFamilies)
    (hα : B0198.Moment.Local.ConstantLocalEntryAtLevel)
    (hδ : B0198.Moment.Local.UnramifiedLocalEntryAtLevel)
    (hγ : B0198.Moment.Local.PrefixPlaceEntryFrobenius)
    (hβ : B0198.Moment.Local.EndpointEntryFrobenius) : CubePhase :=
  cubePhase_of hTame hbig (fun D d => Classical.epsilon_spec (hsec D d))
    (strictLabelInjective hTame hbig hsec) B0198.Moment.Local.admissible_phase hα hδ hγ hβ

end B0198.Moment.Cube
