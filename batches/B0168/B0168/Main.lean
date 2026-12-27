module

public import B0168.CoordinateSubspaces
public import B0168.Threshold

@[expose] public section

namespace B0168

theorem compressionShapeCount : Statements.CompressionShapeCount := by
  refine ⟨fun K _ R _ f d M _ U => ⟨fun p p' hle h => h.mono hle, fun hf => ?_⟩,
    downSetCoordinateSubspace⟩
  obtain ⟨r, hr0, hr1, hr⟩ := exists_injective_zero_one_of_infinite_range f hf
  exact (finrank_le_card_isCompressible f hr0 hr1 hr U).trans
    (card_isCompressible_eq_natCard _ U).ge

theorem compressionThresholdExact : Statements.CompressionThreshold := by
  refine ⟨fun K _ R _ f hf d M _ p U h => ?_, compressionThresholdSharp⟩
  obtain ⟨r, hr0, hr1, hr⟩ := exists_injective_zero_one_of_infinite_range f hf
  exact isCompressible_of_lt f hr0 hr1 hr p U h

theorem compressionVolumeBounds : Statements.CompressionVolume := by
  refine ⟨fun K _ R _ f hf d M _ U hU => ?_, productSupportLowerBound⟩
  obtain ⟨r, hr0, hr1, hr⟩ := exists_injective_zero_one_of_infinite_range f hf
  exact ⟨compressionVolume_of f hr0 hr1 hr U hU,
    fun t hM => dyadicBoxCompression_of f hr0 hr1 hr hM U hU⟩

end B0168
