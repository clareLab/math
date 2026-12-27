module

public import B0168.Main
public import B0168.Statements.Main

public section

namespace B0168

theorem R0421 : Statements.CompressionShapeCount :=
  compressionShapeCount

theorem R0422 : Statements.CompressionThreshold :=
  compressionThresholdExact

theorem R0423 : Statements.CompressionVolume :=
  compressionVolumeBounds

#print axioms R0421
#print axioms R0422
#print axioms R0423

end B0168
