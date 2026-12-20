module

public import B0030.Large
public import B0025.Upper
public import B0030.Statements.Main

@[expose] public section

namespace B0030
open B0025.Statements B0030.Statements

theorem large_grid_compression : LargeGridCompression := by
  intro M pos
  obtain ⟨B, lower⟩ := eventual_lower M pos
  exact ⟨B, fun N k large =>
    ⟨lower N large k, fun le => B0025.Compression.mono le (B0025.upper pos)⟩⟩

end B0030
