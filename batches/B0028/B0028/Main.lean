module

public import B0028.SixBlock
public import B0028.SevenBlock
public import B0028.Statements.Main

@[expose] public section

namespace B0028

universe u v

theorem rateSixth : Statements.RateSixth.{u, v} := by
  intro K _ I _ S T hST
  exact ⟨fun n pos => ⟨(linear_of_grouped hST).six_block n pos, seven_block hST n pos⟩,
    sixth hST⟩

end B0028
