module

public import B0023.Transfer
public import B0023.Tuples
public import B0023.Statements.Main

@[expose] public section

namespace B0023
open Statements

theorem properStableCompression : ProperStableCompression := by
  intro n b k pos
  have : NeZero n := ⟨pos.ne'⟩
  constructor
  · rintro ⟨C⟩
    exact (optimal n b k).mp (of_hollowStar point_hollowStar C)
  · intro hk
    obtain ⟨C⟩ := (optimal n b k).mpr hk
    exact of_scheme C _

end B0023
