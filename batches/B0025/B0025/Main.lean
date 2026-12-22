module

public import B0025.Upper
public import B0025.Small
public import B0025.Statements.Main

@[expose] public section

namespace B0025
open B0023.Statements B0025.Statements

theorem thresholdCompression : ThresholdCompression := by
  refine ⟨fun M N hM => upper hM, fun M N k hM hN => lower hM hN, fun M N k hM hN => ?_,
    fun M k hM => ⟨lower hM le_rfl, fun le => Compression.mono le (scheme_three hM)⟩,
    fun M k hM => two_lower hM, fun M hM => two_upper hM⟩
  exact ⟨lower (by omega) hN, fun le => Compression.mono (by omega) (upper (by omega))⟩

end B0025
