module

public import B0198.Moment.Local.TameGenerator
public import B0198.Moment.Local.ConstantInterpolant
public import B0198.Moment.Local.CyclicSplitting
public import B0198.Moment.Local.TameCup
public import B0198.Moment.Local.BinaryReciprocity
public import B0198.Moment.Local.DecompositionPhase
public import B0198.Moment.Local.TwistedLocal
public import B0198.Moment.Local.TwistedCyclic
public import B0198.Moment.Local.EndpointClass
public import B0198.Moment.Local.AdmissiblePhaseMain
public import B0198.Moment.Local.SectionData
public import B0198.Moment.Local.UnramifiedCoboundary
public import B0198.Moment.Local.EndpointInterpolant
public import B0198.Moment.Local.LevelEntries
public import B0198.Moment.Local.PrefixPlace
public import B0198.Moment.Local.EndpointPlace

public section

namespace B0198.Moment.Local

theorem tameGeneratorVanishing : TameGeneratorVanishing := tame_generator_vanishing

theorem constantLocalEntry : ConstantLocalEntry := constant_local_entry

theorem unramifiedLocalEntry : UnramifiedLocalEntry := unramified_local_entry

theorem tameCupError : TameCupError := tame_cup_error

theorem binaryCupReciprocity : BinaryCupReciprocity := binary_cup_reciprocity

theorem phaseOnL : PhaseOnL := fun F L _ _ _ _ _ => phase_on_decomposition F L

theorem admissiblePhase : AdmissiblePhase := admissible_phase

theorem localEntries : LocalEntries :=
  ⟨twisted_local_cocycle, twisted_local_replacement, twisted_constant_local_entry,
    twisted_unramified_local_entry, endpoint_local_class, unit_class_of_coboundary⟩

theorem sectionFamilies : B0198.Moment.Arith.IsEnlargedAll → SectionFamilies :=
  fun h D d => section_data (h D) d

theorem unramifiedLocalCoboundary : UnramifiedLocalCoboundary := unramified_local_coboundary

theorem unramifiedFiniteLocalCoboundary : UnramifiedFiniteLocalCoboundary :=
  unramified_finite_local_coboundary

theorem localInterpolants : B0198.Moment.Main.LocalColumnLaws → LocalInterpolants :=
  fun h => ⟨unramified_local_interpolant h, constant_local_interpolant h,
    endpoint_local_interpolant h, unramified_local_coboundary⟩

theorem constantLocalEntryAtLevel :
    B0198.Moment.Main.LocalColumnLaws → ConstantLocalEntryAtLevel :=
  constant_local_entry_at_level

theorem unramifiedLocalEntryAtLevel :
    B0198.Moment.Main.LocalColumnLaws → UnramifiedLocalEntryAtLevel :=
  unramified_local_entry_at_level

theorem levelStructures : LevelStructures := level_structures

theorem prefixPlaceEntry : B0198.Moment.Main.LocalColumnLaws → PrefixPlaceEntry :=
  prefix_place_entry

theorem endpointEntry : B0198.Moment.Main.LocalColumnLaws → EndpointEntry :=
  endpoint_entry

theorem localEntriesAtLevel : B0198.Moment.Main.LocalColumnLaws → LocalEntriesAtLevel :=
  fun h => ⟨constant_local_entry_at_level h, unramified_local_entry_at_level h,
    prefix_place_entry h, endpoint_entry h⟩

theorem prefixPlaceEntryFrobenius :
    B0198.Moment.Main.LocalColumnLaws → PrefixPlaceEntryFrobenius :=
  prefix_place_entry_lift

theorem endpointEntryFrobenius : B0198.Moment.Main.LocalColumnLaws → EndpointEntryFrobenius :=
  endpoint_entry_lift

theorem localEntriesAtLevelFrobenius :
    B0198.Moment.Main.LocalColumnLaws → LocalEntriesAtLevelFrobenius :=
  fun h => ⟨constant_local_entry_at_level h, unramified_local_entry_at_level h,
    prefix_place_entry_lift h, endpoint_entry_lift h⟩

end B0198.Moment.Local
